# FiniteInfoCert v1.0.0

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="FiniteInfoCert v1.0.0 Hero Banner" src="assets/hero-light.svg" width="900">
  </picture>
</p>

<p align="center">
  <img alt="Lean 4.37.0 Pure-Init" src="https://img.shields.io/badge/Lean_4.37.0-162_Proofs_%C2%B7_0_Choice-1A73E8">
  <img alt="Palomar 5/5 Kernels" src="https://img.shields.io/badge/Palomar-5%2F5_Kernels-00A859">
  <img alt="C++20 AVX-512F" src="https://img.shields.io/badge/C%2B%2B20-AVX--512F_%2B_Scalar-7C3AED">
  <img alt="License MIT and CC0-1.0" src="https://img.shields.io/badge/License-MIT_%2F_CC0--1.0-D97706">
  <a href="https://doi.org/10.5281/zenodo.25445362"><img alt="DOI 10.5281/zenodo.25445362" src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25445362-0F766E"></a>
  <a href="llms.txt"><img alt="Agents llms.txt" src="https://img.shields.io/badge/Agents-llms.txt-202124"></a>
</p>

<!-- fleet:constellation:start -->
> **Constellation Track:** `geometry / packing-codes` · Independent Research Constellation by [Jordan D. Endres](https://jordanendres.com) ([`@inSeas0n`](https://github.com/inSeas0n) · [ORCID `0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X)) · Index: [`llms.txt`](llms.txt) · Guide: [`AGENTS.md`](AGENTS.md)
<!-- fleet:constellation:end -->

**FiniteInfoCert** is a proof-carrying exact-rational certifier unifying five finite-blocklength coding and information-theory frontiers in constructive Pure-`Init` Lean 4.37.0, zero-dependency C++20/AVX-512F (portable scalar fallback), Z3, and Python (`0` floats in TCB, `0 B` GPU).

It enforces 4-way bit-exact parity (`EmitGoldenVectors.lean` ↔ C++20/AVX-512F ↔ exact `Fraction`/Z3 ↔ operational oracle; `arXiv:2610.08144`) across `69` workloads (`44` Lean golden vectors + `25` sweeps, `0` mismatches) and blocks `12 / 12` adversarial attacks (`0` FN / `0` FP) via `@finiteinfo_guard`.

## 1. Five Verified Pillars & Refuted Failure Modes

| Pillar | Sources | Constructive Algebraic Guarantee | Refuted Bugs |
| :---: | :--- | :--- | :--- |
| **FI1** | `arXiv:2504.07743`, `2609.11368` | Meta-converse LP duality `Σ Q_i T_i ≥ γα − Σ s_i`, `M·β_dual ≤ 1`, Huffman `ℓ_H(M) ∈ [k_M, k_M+1)`, BEC VLF `N*(M,ε;δ) ≥ 0`, `-C/C1 ∈ [-1, 0)` | `BUG1a` (`M=4, ε=1/4`), `BUG1b` (`M=3` unclamped `-5/12`) |
| **FI2** | `arXiv:2603.07526` | ORBGRAND finite-`n` `D = (1/n²)Σ E_i + ((n-1)/n)U_n`, `|D − ((n-1)/n)U_n| ≤ 1/n`, ORB-RCU monotonicity, strict `0 < μ < 1/4` + Chebyshev | `BUG2a` (dropped diag `0 ≠ 1/16`), `BUG2b` (`p_k=3/5 → μ=3/10`) |
| **FI3** | `arXiv:2608.23303` | `q`-deformed skewness absorption iff `3αV² = T`, order matching `n^(1-k/2)`, `BMS(0.1,0.9), n=12 → E₃(-5/2) = -41/960 < 0`, `q`-weight `≥ 0` | `BUG3a` (`α=T/(6V²)` residual `-4`), `BUG3b` (negative tail) |
| **FI4** | `arXiv:2611.04647` | VURC concentric shell separation `‖x−y‖² ≥ d²` (Cauchy–Schwarz), `N_VURC > N_sh`, radial convexity, arbitrary-`K` MAC SIC SINR penalty | `BUG4a` (`Δr=1/2 < d=1`), `BUG4b` (dropped interference `2×`) |
| **FI5** | `arXiv:2604.15295`, `2601.16164` | Plotkin `RM(r,m)` dim & `d_min = 2^(m-r)`, erasure uniqueness `e < 2^(m-r)`, Blocked-RM ⊆ Interleaved-RM rate gap `≥ 0`, Thm. 5 tensor radius `2·d_max·τ < ∏ d_i` | `BUG5a` (`RM(1,3), e=4`), `BUG5b` (`d=(4,4,4), e=8`) |

## 2. Verification & Benchmark Evidence (`0 B` GPU)

- **Lean 4.37.0 + Palomar:** `162` positive theorems (`75` audited in `VerifyAxioms.lean`, `28` pinned in `lean/Challenge.lean`), `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`/`native_decide`/`bv_decide`/`grind` (axioms ⊆ `{propext, Quot.sound}`). All `5 / 5` Palomar kernels pass (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), `10 / 10` `lean/neg/` controls fail elaboration (`rc = 1`), and isolated T2-HN1 axiom injection fails (`rc = 1`).
- **Z3, Red-Team & Anchors:** `34 / 34` deterministic Z3 checks pass (`artifacts/z3_report.json`); `12 / 12` attacks (`ATK-01`..`ATK-12`: `BUG1a`–`BUG5b`, float64 `-1e-12` mirage, tamper/schema) are blocked (`0` FN / `0` FP); `6 / 6` Channel-1 read-only audits pass (`0` external writes).

| Kernel (`N = 32,768`, 9800X3D, `0 B` GPU) | Scalar (`Melem/s`) | AVX-512F (`Melem/s`) | Speedup (`95%` Boot CI, `n_boot = 5,000`) | Parity |
| :--- | :---: | :---: | :---: | :---: |
| `FI1` Meta-Converse Binary Dual | `424.32` | `1,115.51` | **`2.59×`** `[2.56, 2.64]` | 100% |
| `FI2` ORBGRAND `n=4` U-Statistic | `148.68` | `611.57` | **`4.21×`** `[3.70, 4.46]` | 100% |
| `FI3` Edgeworth Cubic `E₃` Check | `1,111.41` | `1,725.39` | **`1.54×`** `[1.53, 1.64]` | 100% |
| `FI4` VURC 4D Concentric `‖x−y‖²` | `563.16` | `991.25` | **`1.77×`** `[1.74, 1.79]` | 100% |
| `FI5` Tensor 3D Thm. 5 Radius | `308.40` | `588.82` | **`1.98×`** `[1.85, 2.01]` | 100% |

## 3. Quickstart & Drop-In Shim

```python
from fractions import Fraction
from finiteinfocert import EdgeworthQCert, certify_edgeworth_q, finiteinfo_guard

cert = EdgeworthQCert(
    n=12,
    V=Fraction(2),
    T=Fraction(12),
    alpha=Fraction(1),
    z=Fraction(3),
    c=Fraction(1, 2),
    phi=Fraction(1, 4),
    u=Fraction(1),
)
assert certify_edgeworth_q(cert).ok


@finiteinfo_guard("edgeworth_q")
def admit_urllc(c: EdgeworthQCert) -> str:
    return f"admitted:alpha={c.alpha}"
```

CLI: `finiteinfocert verify-golden`, `finiteinfocert check --pillar edgeworth_q --file cert.json`, `finiteinfocert audit-anchors`, `finiteinfocert emit-lean --pillar tensor_rm --file cert.json`.

## 4. Reproduce From Source

```bash
# 1. Lean 4.37.0 proofs, Palomar Challenge & golden vectors (sequential)
cd lean && lake build -- -DwarningAsError=true -Dwarn.sorry=true -Dlinter.unusedSimpArgs=true -Dlinter.unusedVariables=true
lake env lean -DwarningAsError=true -Dwarn.sorry=true VerifyAxioms.lean
lake env lean -DwarningAsError=true -Dwarn.sorry=true Challenge.lean
lake env lean -DwarningAsError=true -Dwarn.sorry=true --run EmitGoldenVectors.lean
cd ..

# 2. Native C++20 library (Linux scalar; Windows uses native/build_native.ps1)
g++ -O2 -std=c++20 -ffp-contract=off -fPIC -shared -Wall -Wextra -o artifacts/libfiniteinfo_core.so native/finiteinfo_core.cpp

# 3. Z3 verifier, lints & full test suite
uv sync --locked --extra dev
uv run --no-sync python proofs/symbolic/verify_finiteinfo_z3.py
uv run --no-sync pytest -v && uv run --no-sync ruff check . && uv run --no-sync ty check .
```

## 5. License, Provenance & Disclaimer

Code: [MIT](LICENSE); Lean proofs & golden vectors: [CC0-1.0](LICENSE-DATA-CC0); metadata: [`CITATION.cff`](CITATION.cff), [`codemeta.json`](codemeta.json). Authored by **Jordan D. Endres** (ORCID `0009-0007-1081-324X`) with AI assistance from **Gemini 4 Neon xHigh**; every theorem, solver check, and benchmark receipt is machine-verified locally.

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
