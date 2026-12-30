# Independent Replay Summary: I-18 (`walk18mf77`)

Date: 30 December 2026

## 1. Provenance and Archived SHA-256 Verification
- `results.sha256`: 8 / 8 OK.
- `final/inputs.sha256`: 22 / 22 OK.

## 2. Clean-Room Byte-for-Byte Replays (`final/replay.sh`)
All 11 verification programs ran cleanly in an isolated copy with `python3 -B` and matched `final/checks.log` byte-for-byte:
- `final_checks.py`, `examples.py`, `simplex_check.py`, `corners_check.py`, `double_check.py`, `obstruction.py`, `transitions.py`, `marks.py`, `bridge_check.py`, `sizes_check.py`, `split_test.py`.

## 3. Optimization-Safe `-B -O` Verification (`run_o_safe.py`)
AST import hook rewrites every bare `assert` to unconditional `if not cond: raise RuntimeError(...)` under `python3 -B -O`. All 11 / 11 scripts passed (`403` enforced assertions total):
- `final_checks.py` (`58`), `examples.py` (`29`), `simplex_check.py` (`16`), `corners_check.py` (`71`), `double_check.py` (`27`), `obstruction.py` (`7`), `transitions.py` (`43`), `marks.py` (`51`), `bridge_check.py` (`17`), `sizes_check.py` (`36`), `split_test.py` (`43`).

## 4. Supporting Lean Verification
- **Stock Lean `v4.37.1` `module` mode (`lean/`):** 7 modules (`Walk.{LowerDefault,Corners,Edge,PairEdge,AngleEdge,LowEdge,ShortGram}`), 48 audited declarations strictly within `{propext, Classical.choice, Quot.sound}`, `leanchecker -v` across all 7 roots (see `lean/receipt.json`).
