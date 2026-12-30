"""Inspect the local Lean archive cache or unpack the pinned revision for this build."""
from collections import Counter
from itertools import islice
from pathlib import Path
import re
import subprocess
import sys

from receipt import MATHLIB_REVISION

REVISION = f"mathlib4@{MATHLIB_REVISION}"

def archives():
    for index, path in enumerate(islice((Path.home() / ".cache/mathlib").glob("*.ltar"), 50001)):
        if index == 50000:
            raise RuntimeError("Archive scan exceeded 50000 entries")
        with path.open("rb") as f:
            header = f.read(2048)
        name = header[12:].split(b"\0", 1)[0].decode("utf-8", errors="replace")
        rev = re.search(rb"git=([a-zA-Z0-9_-]+@[0-9a-f]{40})", header)
        yield path, name, rev[1].decode() if rev else "unknown"

def unpack(target: Path) -> None:
    if not target.is_dir() or any(target.iterdir()):
        raise RuntimeError("Expected an empty temporary cache directory")
    selected = {}
    for path, name, revision in archives():
        if revision != REVISION:
            continue
        if not re.fullmatch(r"(?:\./|\.lake/packages/[\w-]+/)\.lake/build/lib/lean/[\w/']+\.trace", name):
            raise RuntimeError(f"Unexpected archive member {name!r}")
        if name in selected:
            raise RuntimeError(f"Duplicate archive for {name}")
        selected[name] = path
    if not selected:
        raise RuntimeError(f"No cached archives for {REVISION}")
    # leantar reads the shared archives in place. Never request deletion on errors.
    subprocess.run(["leantar", "--jobs", "2", "-C", target, "-x", "-"],
                   input="".join(f"{p}\n" for p in selected.values()), text=True,
                   check=True, timeout=300)
    print(f"Loaded {len(selected)} local archives for {REVISION}")


if __name__ == "__main__" and len(sys.argv) == 3 and sys.argv[1] == "--unpack":
    unpack(Path(sys.argv[2]))
elif __name__ == "__main__":
    counts = Counter()
    for p, name, revision in archives():
        if name.endswith(("PiL2.trace", "Linarith.trace", "Aesop.trace", "Batteries.trace", "Basic/Real/Basic.trace")):
            print(p.name, name, revision)
        counts[revision] += 1
    print(counts.most_common(24))
