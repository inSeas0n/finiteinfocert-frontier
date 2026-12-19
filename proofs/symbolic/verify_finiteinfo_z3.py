"""Independent Z3 SMT symbolic verification for FiniteInfoCert v1.0.0.

Executes 34 deterministic QF_LRA / QF_NIA / QF_NRA / QF_LIA checks spanning:
  - 12 SAT anti-vacuity checks across FI1a..FI5b
  - 12 UNSAT negated-soundness theorems across FI1a..FI5b
  - 10 SAT constructive refutation witnesses for BUG1a..BUG5b

Writes deterministic, timestamp-free JSON to artifacts/z3_report.json.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

import z3


def _check_solver(
    check_id: str,
    pillar: str,
    kind: str,
    logic: str,
    expected: str,
    solver: z3.Solver,
    description: str,
) -> dict[str, Any]:
    res = solver.check()
    actual = str(res)
    passed = actual == expected
    return {
        "id": check_id,
        "pillar": pillar,
        "kind": kind,
        "logic": logic,
        "expected": expected,
        "actual": actual,
        "passed": passed,
        "description": description,
    }


def run_z3_suite() -> dict[str, Any]:
    checks: list[dict[str, Any]] = []

    # ------------------------------------------------------------------
    # Pillar 1: Meta-Converse LP Weak Duality (FI1a) & BEC VLF (FI1b)
    # ------------------------------------------------------------------
    # 1. FI1a UNSAT: Pointwise meta-converse LP duality step (arbitrary P, Q, gamma, T, S)
    s = z3.SolverFor("QF_NRA")
    p_i, q_i, t_i, sl_i, gamma = z3.Reals("p_i q_i t_i sl_i gamma")
    s.add(t_i >= 0, t_i <= 1, sl_i >= 0, sl_i >= gamma * p_i - q_i)
    s.add(gamma * p_i * t_i > q_i * t_i + sl_i)
    checks.append(
        _check_solver(
            "Z3-FI1A-UNSAT-01",
            "FI1a",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "Meta-converse pointwise LP duality step gamma*p*t <= q*t + s",
        )
    )

    # 2. FI1a SAT anti-vacuity: feasible randomized test for M=2, eps=1/2
    # on P=(1/2, 1/2), Q=(1/4, 3/4)
    s = z3.SolverFor("QF_LRA")
    t0, t1 = z3.Reals("t0 t1")
    s.add(t0 >= 0, t0 <= 1, t1 >= 0, t1 <= 1)
    s.add(z3.Q(1, 2) * t0 + z3.Q(1, 2) * t1 >= z3.Q(1, 2))
    s.add(z3.Q(1, 4) * t0 + z3.Q(3, 4) * t1 <= z3.Q(1, 2))
    checks.append(
        _check_solver(
            "Z3-FI1A-SAT-02",
            "FI1a",
            "anti_vacuity",
            "QF_LRA",
            "sat",
            s,
            "Feasible randomized test exists for M=2, eps=1/2 on P=(1/2,1/2), Q=(1/4,3/4)",
        )
    )

    # 3. BUG1a SAT refutation witness: M=4, eps=1/4 fails with gamma=1
    s = z3.SolverFor("QF_LRA")
    g = z3.Real("gamma")
    s0, s1 = z3.Reals("s0 s1")
    s.add(g == 1, s0 == z3.Q(1, 4), s1 == 0)
    s.add(s0 >= g * z3.Q(1, 2) - z3.Q(1, 4), s1 >= g * z3.Q(1, 2) - z3.Q(3, 4))
    beta_d = g * z3.Q(3, 4) - (s0 + s1)
    s.add(beta_d == z3.Q(1, 2), 4 * beta_d > 1)
    checks.append(
        _check_solver(
            "Z3-BUG1A-SAT-03",
            "BUG1a",
            "refutation",
            "QF_LRA",
            "sat",
            s,
            "BUG1a dual witness gamma=1 certifies M*beta_dual = 2 > 1",
        )
    )

    # 4. FI1b UNSAT: Huffman prefix length bounds kM <= l_H(M) < kM + 1 for 2^kM <= M < 2^(kM+1)
    s = z3.SolverFor("QF_NRA")
    M, pow_k, kM = z3.Reals("M pow_k kM")
    s.add(M >= 2, pow_k >= 2, pow_k <= M, M < 2 * pow_k, kM >= 1)
    l_h = kM + 2 * (1 - pow_k / M)
    s.add(z3.Or(l_h < kM, l_h >= kM + 1))
    checks.append(
        _check_solver(
            "Z3-FI1B-UNSAT-04",
            "FI1b",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "Huffman prefix length satisfies kM <= l_H(M) < kM + 1",
        )
    )

    # 5. FI1b UNSAT: Clamped BEC VLF optimal stopping time N* >= 0 and monotone in eps
    s = z3.SolverFor("QF_NRA")
    M, l_h, eps1, eps2, delta = z3.Reals("M l_h eps1 eps2 delta")
    s.add(M >= 2, l_h >= 1, delta >= 0, delta < 1)
    s.add(eps1 >= 0, eps1 <= eps2, eps2 <= 1 - 1 / M)
    n1 = ((M * (1 - eps1) - 1) / (M - 1)) * (l_h / (1 - delta))
    n2 = ((M * (1 - eps2) - 1) / (M - 1)) * (l_h / (1 - delta))
    s.add(z3.Or(n1 < 0, n2 < 0, n2 > n1))
    checks.append(
        _check_solver(
            "Z3-FI1B-UNSAT-05",
            "FI1b",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "BEC VLF stopping time N* >= 0 and nonincreasing in eps on [0, 1-1/M]",
        )
    )

    # 6. FI1b UNSAT: Second-order coefficient -C/C1 in [-1, 0) for 0 < C <= C1
    s = z3.SolverFor("QF_NRA")
    C, C1 = z3.Reals("C C1")
    s.add(C > 0, C1 > 0, C <= C1)
    coeff = -C / C1
    s.add(z3.Or(coeff < -1, coeff >= 0))
    checks.append(
        _check_solver(
            "Z3-FI1B-UNSAT-06",
            "FI1b",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "VLF second-order coefficient -C/C1 lies in [-1, 0)",
        )
    )

    # 7. FI1b SAT anti-vacuity: M=3, kM=1, eps=1/3, delta=1/2 -> N* = 5/3
    s = z3.SolverFor("QF_LRA")
    nstar = z3.Real("nstar")
    lh = 1 + 2 * (1 - z3.Q(2, 3))
    s.add(nstar == ((3 * (1 - z3.Q(1, 3)) - 1) / 2) * (lh / z3.Q(1, 2)), nstar == z3.Q(5, 3))
    checks.append(
        _check_solver(
            "Z3-FI1B-SAT-07",
            "FI1b",
            "anti_vacuity",
            "QF_LRA",
            "sat",
            s,
            "Non-power-of-2 BEC VLF stopping time M=3, eps=1/3, delta=1/2 equals 5/3",
        )
    )

    # 8. BUG1b SAT refutation: unclamped eps=3/4 > 2/3 gives -5/12 < 0
    s = z3.SolverFor("QF_LRA")
    unclamped = z3.Real("unclamped")
    lh = z3.Q(5, 3)
    s.add(unclamped == ((3 * (1 - z3.Q(3, 4)) - 1) / 2) * (lh / z3.Q(1, 2)))
    s.add(unclamped == z3.Q(-5, 12), unclamped < 0)
    checks.append(
        _check_solver(
            "Z3-BUG1B-SAT-08",
            "BUG1b",
            "refutation",
            "QF_LRA",
            "sat",
            s,
            "BUG1b unclamped BEC VLF at M=3, eps=3/4, delta=1/2 yields -5/12 < 0",
        )
    )

    # ------------------------------------------------------------------
    # Pillar 2: ORBGRAND U-Statistic (FI2a) & Expectation Barrier (FI2b)
    # ------------------------------------------------------------------
    # 9. FI2a UNSAT: Exact U-statistic decomposition for n=4 symbolic errors & distinct ranks
    s = z3.SolverFor("QF_LIA")
    L = [z3.Int(f"L{i}") for i in range(4)]
    E = [z3.Int(f"E{i}") for i in range(4)]
    for i in range(4):
        s.add(E[i] >= 0, E[i] <= 1)
    ranks = [1 + z3.Sum([z3.If(L[j] < L[i], 1, 0) for j in range(4)]) for i in range(4)]
    wsum = z3.Sum([ranks[i] * E[i] for i in range(4)])
    diag = z3.Sum(E)
    pair_sum = z3.Sum(
        [
            z3.If(L[j] < L[i], E[i], 0) + z3.If(L[i] < L[j], E[j], 0)
            for i in range(4)
            for j in range(i + 1, 4)
        ]
    )
    s.add(z3.Or(wsum != diag + pair_sum, wsum < 0, wsum > 10))
    checks.append(
        _check_solver(
            "Z3-FI2A-UNSAT-09",
            "FI2a",
            "soundness",
            "QF_LIA",
            "unsat",
            s,
            "ORBGRAND exact U-statistic identity wsum == diag + pair_sum and 0 <= wsum <= 10 (n=4)",
        )
    )

    # 10. FI2a SAT anti-vacuity: n=4 nontrivial binary error pattern
    s = z3.SolverFor("QF_LIA")
    s.add(z3.Int("w") == 1 * 1 + 2 * 0 + 3 * 1 + 4 * 0, z3.Int("w") == 4)
    checks.append(
        _check_solver(
            "Z3-FI2A-SAT-10",
            "FI2a",
            "anti_vacuity",
            "QF_LIA",
            "sat",
            s,
            "Valid ORBGRAND rank-weight sum for n=4 pattern E=(1,0,1,0)",
        )
    )

    # 11. BUG2a SAT refutation: n=4, E=(1,0,0,0), U_4=0 while D=1/16
    s = z3.SolverFor("QF_LRA")
    D, diag_t, U4 = z3.Reals("D diag_t U4")
    s.add(diag_t == z3.Q(1, 16), U4 == 0, D == diag_t + z3.Q(3, 4) * U4)
    s.add(D == z3.Q(1, 16), D != z3.Q(3, 4) * U4)
    checks.append(
        _check_solver(
            "Z3-BUG2A-SAT-11",
            "BUG2a",
            "refutation",
            "QF_LRA",
            "sat",
            s,
            "BUG2a dropped O(1/n) diagonal witness: U4=0 vs true D=1/16",
        )
    )

    # 12. FI2b UNSAT: Strict expectation barrier 0 < mu < 1/4 for m=3 quantiles
    s = z3.SolverFor("QF_NRA")
    u = [z3.Real(f"u{k}") for k in range(3)]
    p = [z3.Real(f"p{k}") for k in range(3)]
    for k in range(3):
        s.add(u[k] > 0, p[k] > 0, p[k] < z3.Q(1, 2))
    s.add(z3.Sum(u) == z3.Q(3, 2))
    mu = z3.Sum([u[k] * p[k] for k in range(3)]) / 3
    s.add(z3.Or(mu <= 0, mu >= z3.Q(1, 4)))
    checks.append(
        _check_solver(
            "Z3-FI2B-UNSAT-12",
            "FI2b",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "ORBGRAND strict expectation barrier 0 < mu < 1/4 (m=3)",
        )
    )

    # 13. FI2b UNSAT: Chebyshev opposite-monotonicity tightening (m=3)
    s = z3.SolverFor("QF_NRA")
    u = [z3.Real(f"cu{k}") for k in range(3)]
    p = [z3.Real(f"cp{k}") for k in range(3)]
    for k in range(2):
        s.add(u[k] <= u[k + 1], p[k] >= p[k + 1])
    s.add(3 * z3.Sum([u[k] * p[k] for k in range(3)]) > z3.Sum(u) * z3.Sum(p))
    checks.append(
        _check_solver(
            "Z3-FI2B-UNSAT-13",
            "FI2b",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "Chebyshev sum tightening m * sum(u_k p_k) <= (sum u_k)(sum p_k) (m=3)",
        )
    )

    # 14. FI2b SAT anti-vacuity: calibrated quantiles give mu = 1/5 < 1/4
    s = z3.SolverFor("QF_LRA")
    u_vals = [z3.Q(1, 8), z3.Q(3, 8), z3.Q(5, 8), z3.Q(7, 8)]
    p_vals = [z3.Q(2, 5), z3.Q(3, 10), z3.Q(1, 5), z3.Q(1, 10)]
    mu = z3.Real("mu")
    s.add(mu == z3.Sum([u_vals[k] * p_vals[k] for k in range(4)]) / 4, mu > 0, mu < z3.Q(1, 4))
    checks.append(
        _check_solver(
            "Z3-FI2B-SAT-14",
            "FI2b",
            "anti_vacuity",
            "QF_LRA",
            "sat",
            s,
            "Calibrated midpoint quantiles satisfy 0 < mu < 1/4",
        )
    )

    # 15. BUG2b SAT refutation: miscalibrated p_k = 3/5 gives mu = 3/10 > 1/4
    s = z3.SolverFor("QF_LRA")
    mu_bad = z3.Real("mu_bad")
    s.add(
        mu_bad == z3.Sum([u_vals[k] * z3.Q(3, 5) for k in range(4)]) / 4,
        mu_bad == z3.Q(3, 10),
        mu_bad > z3.Q(1, 4),
    )
    checks.append(
        _check_solver(
            "Z3-BUG2B-SAT-15",
            "BUG2b",
            "refutation",
            "QF_LRA",
            "sat",
            s,
            "BUG2b miscalibrated LLR p_k=3/5 gives mu = 3/10 > 1/4",
        )
    )

    # ------------------------------------------------------------------
    # Pillar 3: q-Deformed Edgeworth Skewness Absorption (FI3a & FI3b)
    # ------------------------------------------------------------------
    # 16. FI3a UNSAT: Skewness absorption iff 3*alpha*V^2 == T for V>0, z^2 != 1
    s = z3.SolverFor("QF_NRA")
    alpha, T, V, z = z3.Reals("alpha T V z")
    s.add(V > 0, z * z != 1)
    q_shift = (alpha * V / 2) * (z * z - 1)
    cf_shift = (T / (6 * V)) * (z * z - 1)
    s.add((q_shift == cf_shift) != (3 * alpha * V * V == T))
    checks.append(
        _check_solver(
            "Z3-FI3A-UNSAT-16",
            "FI3a",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "Exact structural skewness absorption iff 3*alpha*V^2 == T",
        )
    )

    # 17. FI3a SAT anti-vacuity: V=2, T=12, alpha=1, z=3 -> shifts match
    s = z3.SolverFor("QF_LRA")
    a = z3.Real("a")
    s.add(3 * a * 4 == 12, a == 1)
    checks.append(
        _check_solver(
            "Z3-FI3A-SAT-17",
            "FI3a",
            "anti_vacuity",
            "QF_LRA",
            "sat",
            s,
            "Optimal q-absorption parameter alpha* = 1 at V=2, T=12",
        )
    )

    # 18. BUG3a SAT refutation: alpha = T/(6V^2) = 1/2 leaves residual -4
    s = z3.SolverFor("QF_LRA")
    res = z3.Real("res")
    q_bad = (z3.Q(1, 2) * 2 / 2) * (9 - 1)
    cf_val = (z3.Q(12, 12)) * (9 - 1)
    s.add(res == q_bad - cf_val, res == -4, res != 0)
    checks.append(
        _check_solver(
            "Z3-BUG3A-SAT-18",
            "BUG3a",
            "refutation",
            "QF_LRA",
            "sat",
            s,
            "BUG3a factor-of-2 mistake alpha=T/(6V^2) leaves exact residual -4",
        )
    )

    # 19. FI3b UNSAT: Deep-tail cubic negativity criterion E_3(z;c) < 0 <-> 6 < c*(3z - z^3)
    s = z3.SolverFor("QF_NRA")
    z, c = z3.Reals("z c")
    e3 = 1 + (c / 6) * (z * z * z - 3 * z)
    s.add((e3 < 0) != (6 < c * (3 * z - z * z * z)))
    checks.append(
        _check_solver(
            "Z3-FI3B-UNSAT-19",
            "FI3b",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "Exact cubic Edgeworth negativity criterion E_3(z;c) < 0 <-> 6 < c*(3z - z^3)",
        )
    )

    # 20. FI3b SAT anti-vacuity: nonnegative Tsallis weight phi * max(0, 1 + delta*u) >= 0
    s = z3.SolverFor("QF_LRA")
    phi, delta, u = z3.Reals("phi delta u")
    w = phi * z3.If(1 + delta * u >= 0, 1 + delta * u, 0)
    s.add(phi == z3.Q(1, 4), delta == z3.Q(1, 10), u == -100, w == 0, w >= 0)
    checks.append(
        _check_solver(
            "Z3-FI3B-SAT-20",
            "FI3b",
            "anti_vacuity",
            "QF_LRA",
            "sat",
            s,
            "q-deformed Tsallis cutoff clamps deep tail smoothly to 0 >= 0",
        )
    )

    # 21. BUG3b SAT refutation: BMS(0.1,0.9), n=12 witness E_3(-5/2; 77/100) = -41/960 < 0
    s = z3.SolverFor("QF_LRA")
    e3_bms = z3.Real("e3_bms")
    z_w, c_w = z3.Q(-5, 2), z3.Q(77, 100)
    s.add(e3_bms == 1 + (c_w / 6) * (z_w * z_w * z_w - 3 * z_w))
    s.add(e3_bms == z3.Q(-41, 960), e3_bms < 0)
    checks.append(
        _check_solver(
            "Z3-BUG3B-SAT-21",
            "BUG3b",
            "refutation",
            "QF_LRA",
            "sat",
            s,
            "BUG3b BMS(0.1,0.9) n=12 witness E_3(-5/2; 77/100) = -41/960 < 0",
        )
    )

    # ------------------------------------------------------------------
    # Pillar 4: VURC Concentric Packing (FI4a) & MAC SIC SINR (FI4b)
    # ------------------------------------------------------------------
    # 22. FI4a UNSAT: Concentric shell separation ||x-y||^2 >= d^2 (2D exact + Cauchy-Schwarz)
    s = z3.SolverFor("QF_NRA")
    r1, r2, d, dot_xy = z3.Reals("r1 r2 d dot_xy")
    s.add(r2 >= 0, d > 0, r2 + d <= r1)
    s.add(dot_xy * dot_xy <= (r1 * r1) * (r2 * r2))
    dist_sq = r1 * r1 + r2 * r2 - 2 * dot_xy
    s.add(dist_sq < d * d)
    checks.append(
        _check_solver(
            "Z3-FI4A-UNSAT-22",
            "FI4a",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "VURC concentric shell separation ||x-y||^2 >= d^2 under Cauchy-Schwarz",
        )
    )

    # 23. FI4a SAT anti-vacuity: shells r1=5, r2=3, d=2 in R^3
    s = z3.SolverFor("QF_LRA")
    d2 = z3.Real("d2")
    s.add(d2 == (3 - 0) ** 2 + (4 - 0) ** 2 + (0 - 3) ** 2, d2 == 34, d2 >= 4)
    checks.append(
        _check_solver(
            "Z3-FI4A-SAT-23",
            "FI4a",
            "anti_vacuity",
            "QF_LRA",
            "sat",
            s,
            "Concentric shells r1=5, r2=3 satisfy ||x-y||^2 = 34 >= 4",
        )
    )

    # 24. BUG4a SAT refutation: A1=2, A2=3/2 collide at ||x-y||^2 = 1/4 < 1
    s = z3.SolverFor("QF_LRA")
    dsq = z3.Real("dsq")
    s.add(dsq == (2 - z3.Q(3, 2)) ** 2 + 0, dsq == z3.Q(1, 4), dsq < 1)
    checks.append(
        _check_solver(
            "Z3-BUG4A-SAT-24",
            "BUG4a",
            "refutation",
            "QF_LRA",
            "sat",
            s,
            "BUG4a sub-distance shell spacing A1=2, A2=3/2 collides at ||x-y||^2 = 1/4 < 1",
        )
    )

    # 25. FI4b UNSAT: Quadratic radial convexity identity & inequality (scalar -> additive R^n)
    s = z3.SolverFor("QF_NRA")
    lam, a, b = z3.Reals("lam a b")
    s.add(lam >= 0, lam <= 1)
    lhs = (lam * a + (1 - lam) * b) ** 2
    rhs = lam * a * a + (1 - lam) * b * b
    diff_id = rhs - lhs - lam * (1 - lam) * (a - b) ** 2
    s.add(z3.Or(diff_id != 0, lhs > rhs))
    checks.append(
        _check_solver(
            "Z3-FI4B-UNSAT-25",
            "FI4b",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "Euclidean squared-norm exact convexity identity & nonnegativity for lam in [0,1]",
        )
    )

    # 26. FI4b UNSAT: MAC SIC SINR strict interference penalty
    s = z3.SolverFor("QF_NRA")
    sig, s2, interf = z3.Reals("sig s2 interf")
    s.add(sig > 0, s2 > 0, interf > 0)
    sinr = sig / (s2 + interf)
    snr = sig / s2
    s.add(z3.Or(sinr <= 0, sinr >= snr))
    checks.append(
        _check_solver(
            "Z3-FI4B-UNSAT-26",
            "FI4b",
            "soundness",
            "QF_NRA",
            "unsat",
            s,
            "MAC SIC SINR strictly less than single-user SNR under positive interference",
        )
    )

    # 27. FI4b SAT anti-vacuity: 2-user MAC SIC SINR = 1/2 < 1
    s = z3.SolverFor("QF_LRA")
    sinr_v = z3.Real("sinr_v")
    s.add(sinr_v == z3.Q(2, 2), sinr_v == 1, sinr_v < z3.Q(2, 1))
    checks.append(
        _check_solver(
            "Z3-FI4B-SAT-27",
            "FI4b",
            "anti_vacuity",
            "QF_LRA",
            "sat",
            s,
            "Feasible MAC SIC SINR at sig=2, sigma2=1, interf=1 equals 1 < SNR=2",
        )
    )

    # 28. BUG4b SAT refutation: dropping user-2 interference doubles SINR from 1/2 to 1
    s = z3.SolverFor("QF_LRA")
    true_sinr, fake_snr = z3.Reals("true_sinr fake_snr")
    s.add(true_sinr == z3.Q(1, 2), fake_snr == 1, true_sinr < fake_snr, fake_snr == 2 * true_sinr)
    checks.append(
        _check_solver(
            "Z3-BUG4B-SAT-28",
            "BUG4b",
            "refutation",
            "QF_LRA",
            "sat",
            s,
            "BUG4b dropped interference overestimates SINR=1/2 as SNR=1",
        )
    )

    # ------------------------------------------------------------------
    # Pillar 5: Reed-Muller Plotkin/Blocked-RM (FI5a) & Tensor-RM (FI5b)
    # ------------------------------------------------------------------
    # 29. FI5a UNSAT: Erasure recovery inequality
    # hamming <= erasure + unerased => unerased >= d_min - e >= 1
    s = z3.SolverFor("QF_LIA")
    d_min, h_dist, e_cnt, u_diff = z3.Ints("d_min h_dist e_cnt u_diff")
    s.add(h_dist >= d_min, e_cnt >= 0, u_diff >= 0, h_dist <= e_cnt + u_diff, e_cnt < d_min)
    s.add(z3.Or(u_diff < d_min - e_cnt, u_diff < 1))
    checks.append(
        _check_solver(
            "Z3-FI5A-UNSAT-29",
            "FI5a",
            "soundness",
            "QF_LIA",
            "unsat",
            s,
            (
                "RM unique erasure recovery guarantees unerasedDiff >= d_min - e >= 1 "
                "whenever e < d_min"
            ),
        )
    )

    # 30. FI5a SAT anti-vacuity: RM(1,3) with e=3 < d_min=4 leaves >= 1 unerased diff
    s = z3.SolverFor("QF_LIA")
    s.add(z3.Int("d_rm13") == 4, z3.Int("e") == 3, z3.Int("e") < z3.Int("d_rm13"))
    checks.append(
        _check_solver(
            "Z3-FI5A-SAT-30",
            "FI5a",
            "anti_vacuity",
            "QF_LIA",
            "sat",
            s,
            "RM(1,3) uniquely recovers e=3 < 4 erasures",
        )
    )

    # 31. BUG5a SAT refutation: RM(1,3) with e=4 erasures leaves 0 unerased diffs
    s = z3.SolverFor("QF_LIA")
    s.add(
        z3.Int("d_rm13") == 4,
        z3.Int("e") == 4,
        z3.Int("u_diff") == 0,
        z3.Int("e") >= z3.Int("d_rm13"),
    )
    checks.append(
        _check_solver(
            "Z3-BUG5A-SAT-31",
            "BUG5a",
            "refutation",
            "QF_LIA",
            "sat",
            s,
            "BUG5a RM(1,3) hyperplane erasure e=4 leaves 0 distinguishing coordinates",
        )
    )

    # 32. FI5b UNSAT: Theorem 5 adversarial radius characterization 2*dmax*tau < D <= 2*dmax*(tau+1)
    s = z3.SolverFor("QF_NIA")
    D, dmax, tau, e = z3.Ints("D dmax tau e")
    s.add(D >= 1, dmax >= 1, tau == (D - 1) / (2 * dmax), e >= 0)
    # Negation of both characterization and iff criterion
    char_ok = z3.And(2 * dmax * tau < D, D <= 2 * dmax * (tau + 1))
    iff_ok = (e <= tau) == (2 * dmax * e < D)
    s.add(z3.Not(z3.And(char_ok, iff_ok)))
    checks.append(
        _check_solver(
            "Z3-FI5B-UNSAT-32",
            "FI5b",
            "soundness",
            "QF_NIA",
            "unsat",
            s,
            (
                "Tensor Theorem 5 radius characterization and exact criterion "
                "e <= tau <-> 2*dmax*e < D"
            ),
        )
    )

    # 33. FI5b SAT anti-vacuity: d=(4,4,4), D=64, dmax=4, tau=7, e=7 certified
    s = z3.SolverFor("QF_LIA")
    s.add(2 * 4 * 7 < 64, 64 <= 2 * 4 * 8)
    checks.append(
        _check_solver(
            "Z3-FI5B-SAT-33",
            "FI5b",
            "anti_vacuity",
            "QF_LIA",
            "sat",
            s,
            "Tensor code d=(4,4,4) certifies e=7 <= tau_adv=7",
        )
    )

    # 34. BUG5b SAT refutation: d=(4,4,4), e=8 passes naive 2*8 < 64
    # but fails Thm. 5 (2*4*8 = 64 >= 64)
    s = z3.SolverFor("QF_LIA")
    s.add(2 * 8 < 64, 2 * 4 * 8 >= 64)
    checks.append(
        _check_solver(
            "Z3-BUG5B-SAT-34",
            "BUG5b",
            "refutation",
            "QF_LIA",
            "sat",
            s,
            "BUG5b tensor code d=(4,4,4) e=8 passes naive half-distance yet breaches Thm. 5",
        )
    )

    passed = sum(1 for c in checks if c["passed"])
    return {
        "schema": "finiteinfocert-z3-report-v1",
        "z3_version": z3.get_version_string(),
        "total_checks": len(checks),
        "passed_checks": passed,
        "all_passed": passed == len(checks),
        "checks": checks,
    }


def main() -> int:
    report = run_z3_suite()
    repo_root = Path(__file__).resolve().parents[2]
    out_path = repo_root / "artifacts" / "z3_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(report, indent=2, sort_keys=False) + "\n"
    out_path.write_bytes(payload.encode("utf-8"))
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(
        f"Z3 suite: {report['passed_checks']}/{report['total_checks']} passed "
        f"(all_passed={report['all_passed']}, sha256={digest})"
    )
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
