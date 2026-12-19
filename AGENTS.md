# AGENTS.md — FiniteInfoCert v1.0.0

## Scope & Invariants
- Track: `geometry / packing-codes` · Strictly `0 B` GPU (`CUDA_VISIBLE_DEVICES=-1`).
- Zero floats in the TCB (`RatQ` / Python `Fraction` / overflow-checked C++20 `Int128`).
- Lean 4.37.0 (`lean/`) is strictly Pure-`Init`: `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`/`native_decide`/`bv_decide`/`grind` (axioms `<= {propext, Quot.sound}`).
- Always run Lean commands sequentially (`concurrency: 1`) from inside `lean/` with `ELAN_NO_UPDATE=1` so `VerifyAxioms.lean` and `Challenge.lean` never read stale `.olean` files.
- Never edit `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json`, or `lean/Challenge.lean` without recomputing `comparator_hash` in `comparator.json`.

## Verification Commands
1. Lean + Palomar + Golden Vectors (sequential from `lean/`):
   - `lake build -- -DwarningAsError=true -Dwarn.sorry=true -Dlinter.unusedSimpArgs=true -Dlinter.unusedVariables=true`
   - `lake env lean -DwarningAsError=true -Dwarn.sorry=true VerifyAxioms.lean`
   - `lake env lean -DwarningAsError=true -Dwarn.sorry=true Challenge.lean`
   - `lake env lean -DwarningAsError=true -Dwarn.sorry=true --run EmitGoldenVectors.lean`
   - Confirm all 10 `lean/neg/neg_01..10.lean` fail elaboration (`rc = 1`).
2. Native library:
   - Windows: `pwsh -NoLogo -NoProfile -NonInteractive -File native/build_native.ps1`
   - Linux: `g++ -O2 -std=c++20 -ffp-contract=off -fPIC -shared -Wall -Wextra -o artifacts/libfiniteinfo_core.so native/finiteinfo_core.cpp`
3. Python / Z3 / Tests / Lints:
   - `uv run --no-sync python proofs/symbolic/verify_finiteinfo_z3.py`
   - `uv run --no-sync pytest -v && uv run --no-sync ruff check . && uv run --no-sync ruff format --check . && uv run --no-sync ty check .`
4. Channel-1 audits in `src/finiteinfocert/local_anchor_audit.py` are strictly read-only (`?mode=ro&immutable=1`, `0` external writes) with synthetic CI fallback.
