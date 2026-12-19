"""Pillar 2 (FI2a & FI2b): ORBGRAND Exact U-Statistic Decomposition & Expectation Barrier."""

from __future__ import annotations

from fractions import Fraction

from .ir import CertResult, ORBGRANDCert
from .rat_q import fraction_to_dict, sum_fractions


def rank_in(lambdas: tuple[int, ...], x: int) -> int:
    return 1 + sum(1 for y in lambdas if y < x)


def weighted_rank_sum(pairs: tuple[tuple[int, int], ...]) -> int:
    lambdas = tuple(lam for lam, _ in pairs)
    return sum(rank_in(lambdas, lam) * err for lam, err in pairs)


def diag_sum(pairs: tuple[tuple[int, int], ...]) -> int:
    return sum(err for _, err in pairs)


def unordered_pair_sum(pairs: tuple[tuple[int, int], ...]) -> int:
    total = 0
    n = len(pairs)
    for i in range(n):
        li, ei = pairs[i]
        for j in range(i + 1, n):
            lj, ej = pairs[j]
            if lj < li:
                total += ei
            if li < lj:
                total += ej
    return total


def metric_d(pairs: tuple[tuple[int, int], ...]) -> Fraction:
    n = len(pairs)
    if n < 2:
        return Fraction(0, 1)
    return Fraction(weighted_rank_sum(pairs), n * n)


def diag_term(pairs: tuple[tuple[int, int], ...]) -> Fraction:
    n = len(pairs)
    if n < 2:
        return Fraction(0, 1)
    return Fraction(diag_sum(pairs), n * n)


def u_stat(pairs: tuple[tuple[int, int], ...]) -> Fraction:
    n = len(pairs)
    if n < 2:
        return Fraction(0, 1)
    return Fraction(unordered_pair_sum(pairs), n * (n - 1))


def orb_rcu_term(M: int, p_comp: Fraction) -> Fraction:
    return min(Fraction(1, 1), Fraction(max(0, M - 1), 1) * p_comp)


def metric_expectation(u: tuple[Fraction, ...], p: tuple[Fraction, ...]) -> Fraction:
    if len(u) == 0:
        return Fraction(0, 1)
    return Fraction(1, len(u)) * sum_fractions([uk * pk for uk, pk in zip(u, p, strict=False)])


def check_chebyshev_tightening(u: tuple[Fraction, ...], p: tuple[Fraction, ...]) -> bool:
    """Verify m * sum(u_k * p_k) <= (sum u_k) * (sum p_k)."""
    if len(u) != len(p):
        return False
    m = len(u)
    dot = sum_fractions([uk * pk for uk, pk in zip(u, p, strict=False)])
    return Fraction(m, 1) * dot <= sum_fractions(u) * sum_fractions(p)


def verify_orbgrand(
    cert: ORBGRANDCert,
    *,
    claimed_metric_d: Fraction | None = None,
) -> CertResult:
    """Bit-exact Python mirror of Lean `FiniteInfoCert.ORBGRAND.verifyORBGRAND`."""
    d_val = metric_d(cert.pairs)
    dg_val = diag_term(cert.pairs)
    u_val = u_stat(cert.pairs)
    rcu_val = orb_rcu_term(cert.M, cert.p_comp)
    mu_val = metric_expectation(cert.u, cert.p)

    outputs = {
        "metric_d": fraction_to_dict(d_val),
        "diag_term": fraction_to_dict(dg_val),
        "u_stat": fraction_to_dict(u_val),
        "orb_rcu": fraction_to_dict(rcu_val),
        "metric_mu": fraction_to_dict(mu_val),
    }

    n = len(cert.pairs)
    if n < 2 or any(err < 0 or err > 1 for _, err in cert.pairs):
        return CertResult("FI2", False, "orbgrand_ustat_diag_omission", outputs)
    expected_decomp = dg_val + Fraction(n - 1, n) * u_val
    if d_val != expected_decomp:
        return CertResult("FI2", False, "orbgrand_ustat_diag_omission", outputs)
    if claimed_metric_d is not None and claimed_metric_d != d_val:
        return CertResult(
            "FI2",
            False,
            "orbgrand_ustat_diag_omission",
            outputs,
            witness={"claimed_D": str(claimed_metric_d), "exact_D": str(d_val)},
        )
    if cert.M < 1 or not (0 <= cert.p_comp <= 1):
        return CertResult("FI2", False, "orbgrand_rcu_domain_breach", outputs)
    m = len(cert.u)
    if m == 0 or m != len(cert.p):
        return CertResult("FI2", False, "orbgrand_mu_quarter_breach", outputs)
    if any(x <= 0 for x in cert.u) or sum_fractions(cert.u) != Fraction(m, 2):
        return CertResult("FI2", False, "orbgrand_mu_quarter_breach", outputs)
    half = Fraction(1, 2)
    if any(y <= 0 or y >= half for y in cert.p):
        return CertResult(
            "FI2",
            False,
            "orbgrand_mu_quarter_breach",
            outputs,
            witness={"metric_mu": str(mu_val)},
        )
    if not (0 < mu_val < Fraction(1, 4)):
        return CertResult(
            "FI2",
            False,
            "orbgrand_mu_quarter_breach",
            outputs,
            witness={"metric_mu": str(mu_val)},
        )

    return CertResult("FI2", True, "certified", outputs)
