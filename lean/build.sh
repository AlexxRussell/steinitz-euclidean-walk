#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export ELAN_HOME="$HOME/.local/share/left-to-solve/elan"
export PATH="$ELAN_HOME/toolchains/leanprover--lean4---v4.37.1/bin:$PATH"
MATH="$HOME/Desktop/Projects/math"
PKGS="$MATH/palomar-batch-d-20261230/erdos558/.lake/packages"
SLOT="$MATH/orch47/lean_ops/compile_slot.sh"
MEM="$MATH/orch47/lean_ops/memguard.sh"
scratch="$(mktemp -d "$PWD/.walk-build.XXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
mathlib="$PKGS/mathlib/.lake/build/lib/lean"
if [[ ! -f "$mathlib/Mathlib/Analysis/InnerProductSpace/PiL2.olean" ]]; then
  # The shared checkout can be cleaned by another job. Use only the pinned
  # revision from the local archive cache, with no Lake update or download.
  python3 -B cache_inventory.py --unpack "$scratch"
  mathlib="$scratch/.lake/build/lib/lean"
  PKGS="$scratch/.lake/packages"
fi
export LEAN_PATH="$PWD/build:$mathlib"
for package in batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible; do
  LEAN_PATH="$LEAN_PATH:$PKGS/$package/.lake/build/lib/lean"
done

modules=(LowerDefault Corners Edge PairEdge AngleEdge LowEdge ShortGram)
flags=(-t0 -j2 -DwarningAsError=true)
mkdir -p build/Walk
rm -f receipt.json audit.log leanchecker.log
for m in "${modules[@]}"; do
  rm -f "build/Walk/$m".{olean,olean.private,olean.server,ir,ir.sig}
done

lean --version | tee build.log
echo "[flags] ${flags[*]}" | tee -a build.log
for m in "${modules[@]}"; do
  echo "[compile] Walk.$m" | tee -a build.log
  "$SLOT" -- "$MEM" -- lean "${flags[@]}" -R src -o "build/Walk/$m.olean" \
    "src/Walk/$m.lean" 2>&1 | tee -a build.log
done

# Compress the private proof data on macOS. A second copy releases excess
# allocation in the resource fork. Keep the originals on unsupported volumes.
if [[ -x /usr/bin/ditto ]]; then
  for file in build/Walk/*.olean.private; do
    if /usr/bin/ditto --noclone --hfsCompression "$file" "$scratch/packed" &&
       cmp -s "$file" "$scratch/packed" &&
       /usr/bin/ditto --noclone --preserveHFSCompression "$scratch/packed" "$scratch/trimmed" &&
       cmp -s "$file" "$scratch/trimmed"; then
      mv -f "$scratch/trimmed" "$file"
    fi
    rm -f "$scratch/packed" "$scratch/trimmed"
  done
fi

echo "[audit] Audit.lean" | tee -a build.log
"$SLOT" -- "$MEM" -- lean "${flags[@]}" Audit.lean > audit.log 2>&1

: > leanchecker.log
for m in "${modules[@]}"; do
  root="Walk.$m"
  echo "=== leanchecker -v $root ===" | tee -a leanchecker.log
  rc=0
  leanchecker -v "$root" >> leanchecker.log 2>&1 || rc=$?
  echo "status $rc" >> leanchecker.log
  if ((rc != 0)); then exit "$rc"; fi
done

python3 -B receipt.py --write
echo "ALL OK"
