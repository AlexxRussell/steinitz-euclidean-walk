"""Verify or write receipt.json for Q18 Walk Lean v4.37.1 module-mode suite."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BIN = Path.home() / ".local/share/left-to-solve/elan/toolchains/leanprover--lean4---v4.37.1/bin"
MODULES = ("LowerDefault", "Corners", "Edge", "PairEdge", "AngleEdge", "LowEdge", "ShortGram")
PARTS = ("olean", "olean.private", "olean.server", "ir", "ir.sig")
ROOTS = [f"Walk.{m}" for m in MODULES]
SOURCES = [f"src/Walk/{m}.lean" for m in MODULES] + ["Audit.lean"]
OUTPUTS = [f"build/Walk/{m}.{ext}" for m in MODULES for ext in PARTS]
LOGS = ["build.log", "audit.log", "leanchecker.log"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB_REVISION = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"


def sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def check_audit_log() -> int:
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", audit, re.MULTILINE)
    require(len(names) == len(set(names)) == 48, "Expected 48 distinct audit targets")
    lines = (ROOT / "audit.log").read_text(encoding="utf-8").splitlines()
    require(len(lines) == len(names), "Incomplete audit or extra diagnostics")
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        require(match is not None and match[1] == name, f"Expected audit for {name}")
        require(set(match[2].split(", ")) <= ALLOWED_AXIOMS, f"Unexpected axiom in {line}")
    return len(lines)


def check_build_and_replay(version: str) -> int:
    expected = [version, "[flags] -t0 -j2 -DwarningAsError=true"]
    expected.extend(f"[compile] {root}" for root in ROOTS)
    expected.append("[audit] Audit.lean")
    require((ROOT / "build.log").read_text().splitlines() == expected,
            "Build log mismatch or unexpected diagnostics")
    replay = (ROOT / "leanchecker.log").read_text().splitlines()
    require(len(replay) == 3 * len(ROOTS), "Incomplete replay or extra diagnostics")
    for i, root in enumerate(ROOTS):
        require(replay[3*i:3*i+3] == [
            f"=== leanchecker -v {root} ===", f"replaying {root}", "status 0"
        ], f"Missing or failed replay for {root}")
    return replay.count("status 0")


def make_receipt() -> dict:
    version = subprocess.check_output([BIN / "lean", "--version"], text=True, timeout=15).strip()
    require(version.startswith("Lean (version 4.37.1,"), "Unexpected Lean version")
    require("/" + "Users/" not in (ROOT / "build.sh").read_text(), "Absolute user path in build.sh")
    build = ROOT / "build"
    require(list(build.iterdir()) == [build / "Walk"] and
            set((build / "Walk").iterdir()) == {ROOT / o for o in OUTPUTS},
            "Build must contain only the expected Walk artifacts")
    total_bytes = sum((ROOT / o).stat().st_size for o in OUTPUTS)
    passed = check_build_and_replay(version)
    count = check_audit_log()
    return {
        "lean_version": version,
        "lean_sha256": sha256(BIN / "lean"),
        "leanchecker_sha256": sha256(BIN / "leanchecker"),
        "mathlib_shared_cache": "Local shared Mathlib v4.37.1 cache",
        "mathlib_revision": MATHLIB_REVISION,
        "sources_sha256": {s: sha256(ROOT / s) for s in SOURCES},
        "build_sha256": sha256(ROOT / "build.sh"),
        "cache_script_sha256": sha256(ROOT / "cache_inventory.py"),
        "receipt_script_sha256": sha256(ROOT / "receipt.py"),
        "artifacts_sha256": {o: sha256(ROOT / o) for o in OUTPUTS},
        "build_bytes": total_bytes,
        "logs_sha256": {l: sha256(ROOT / l) for l in LOGS},
        "theorem_count": count,
        "all_standard_axioms": True,
        "leanchecker_roots": ROOTS,
        "leanchecker_roots_passed": passed,
    }


if __name__ == "__main__":
    data = json.dumps(make_receipt(), indent=2) + "\n"
    require("/" + "Users/" not in data, "Absolute user path in receipt")
    if "--write" in sys.argv:
        (ROOT / "receipt.json").write_text(data, encoding="utf-8")
        print("WROTE receipt.json")
    else:
        got = (ROOT / "receipt.json").read_text(encoding="utf-8")
        require(got == data, "receipt.json mismatch")
        print("VERIFIED receipt.json")
