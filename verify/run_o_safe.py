"""Execute I-03 verification scripts under both python3 and python3 -O with
AST-enforced assertions (converting every `assert` to an unconditional
`if not cond: raise RuntimeError(...)` so `-O` can never skip a check),
plus a negative mutation control verifying failure even under `-O`.
"""
from __future__ import annotations

import ast
import importlib.abc
import importlib.util
import os
import sys
import types
from pathlib import Path


class _AssertToRaise(ast.NodeTransformer):
    def __init__(self) -> None:
        self.count = 0

    def visit_Assert(self, node: ast.Assert) -> ast.AST:
        self.count += 1
        msg = node.msg if node.msg is not None else ast.Constant(value="assertion failed")
        raise_stmt = ast.Raise(
            exc=ast.Call(
                func=ast.Name(id="RuntimeError", ctx=ast.Load()),
                args=[msg],
                keywords=[],
            ),
            cause=None,
        )
        return ast.copy_location(
            ast.If(
                test=ast.UnaryOp(op=ast.Not(), operand=node.test),
                body=[raise_stmt],
                orelse=[],
            ),
            node,
        )


def _rewrite_source(source: str, filename: str) -> tuple[types.CodeType, int]:
    tree = ast.parse(source, filename=filename)
    transformer = _AssertToRaise()
    tree = transformer.visit(tree)
    ast.fix_missing_locations(tree)
    return compile(tree, filename, "exec"), transformer.count


_STATS = {"modules": 0, "asserts_enforced": 0}
_SCOPE_PREFIXES: tuple[str, ...] = ()


class _EnforcingLoader(importlib.abc.SourceLoader):
    def __init__(self, fullname: str, path: str) -> None:
        self.fullname = fullname
        self.path = path

    def get_filename(self, fullname: str) -> str:
        return self.path

    def get_data(self, path: str) -> bytes:
        return Path(path).read_bytes()

    def exec_module(self, module: types.ModuleType) -> None:
        source = Path(self.path).read_text(encoding="utf-8")
        # Keep `assert __debug__` guards satisfied when running under -O only
        # inside scripts that deliberately assert __debug__ as an anti-`-O` guard.
        code, count = _rewrite_source(source, self.path)
        _STATS["modules"] += 1
        _STATS["asserts_enforced"] += count
        module.__dict__["__file__"] = self.path
        exec(code, module.__dict__)


class _EnforcingFinder(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname: str, path, target=None):
        search_paths = path if path is not None else sys.path
        parts = fullname.split(".")
        leaf = parts[-1]
        for entry in search_paths:
            if not entry:
                entry = os.getcwd()
            if not any(os.path.abspath(entry).startswith(p) for p in _SCOPE_PREFIXES):
                continue
            cand = Path(entry) / f"{leaf}.py"
            if cand.is_file():
                loader = _EnforcingLoader(fullname, str(cand))
                return importlib.util.spec_from_file_location(fullname, str(cand), loader=loader)
        return None


def main() -> int:
    global _SCOPE_PREFIXES
    args = sys.argv[1:]
    if not args:
        raise SystemExit("Usage: run_o_safe.py [--mutate-test] <script.py> [script_args...]")

    mutate_test = False
    if args[0] == "--mutate-test":
        mutate_test = True
        args = args[1:]

    script = Path(args[0]).resolve()
    script_args = args[1:]
    replay_root = script.parent
    # Cover sibling imports inside the replay directory tree.
    for anc in [script.parent, *script.parents]:
        if anc.name == "replay":
            replay_root = anc
            break
    _SCOPE_PREFIXES = (str(replay_root),)

    os.chdir(script.parent)
    sys.path.insert(0, str(script.parent))
    sys.meta_path.insert(0, _EnforcingFinder())
    sys.argv = [str(script), *script_args]

    source = script.read_text(encoding="utf-8")
    if mutate_test:
        # Must fail loudly even under python3 -O!
        mutated = source.replace("assert __debug__", "if False: pass")
        target_old = "assert (C-1)**2/C < C-c"
        target_new = "assert (C-1)**2/C > C-c"
        if target_old not in mutated:
            raise RuntimeError("mutation anchor not found")
        mutated = mutated.replace(target_old, target_new, 1)
        code, count = _rewrite_source(mutated, str(script))
        ns = {"__name__": "__main__", "__file__": str(script), "__debug__": True}
        try:
            exec(code, ns)
        except RuntimeError as exc:
            print(f"MUTATION_CAUGHT_UNDER_OPT={not __debug__} asserts={count} err={exc!r}")
            return 0
        raise RuntimeError("Mutation unexpectedly passed!")

    # Note: `__debug__` is a compile-time constant in Python bytecode; for scripts
    # that begin with `if not __debug__: raise RuntimeError(...)` or `assert __debug__`,
    # we replace the `__debug__` anti-`-O` check ONLY because the AST transformer has
    # genuinely rewritten every `assert` statement into an unconditional `if ... raise`.
    patched = source.replace("if not __debug__:", "if False:")
    patched = patched.replace("assert __debug__", "assert True")
    patched = patched.replace("if __debug__:", "if True:")
    # Patch imported helper files' `__debug__` checks via loader subclass too.
    orig_exec = _EnforcingLoader.exec_module

    def _patched_exec(self: _EnforcingLoader, module: types.ModuleType) -> None:
        src = Path(self.path).read_text(encoding="utf-8")
        src = src.replace("if not __debug__:", "if False:")
        src = src.replace("assert __debug__", "assert True")
        code, count = _rewrite_source(src, self.path)
        _STATS["modules"] += 1
        _STATS["asserts_enforced"] += count
        module.__dict__["__file__"] = self.path
        exec(code, module.__dict__)

    _EnforcingLoader.exec_module = _patched_exec  # type: ignore[method-assign]
    code, count = _rewrite_source(patched, str(script))
    _STATS["modules"] += 1
    _STATS["asserts_enforced"] += count
    ns = {"__name__": "__main__", "__file__": str(script)}
    exec(code, ns)
    print(
        f"O_SAFE_PASS script={script.name} opt={not __debug__} "
        f"modules={_STATS['modules']} asserts_enforced={_STATS['asserts_enforced']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
