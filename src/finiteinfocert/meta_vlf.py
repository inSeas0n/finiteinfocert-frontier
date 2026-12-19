"""Pillar 1 (FI1a & FI1b): Exact Meta-Converse LP Weak Duality & BEC VLF Stopping."""

from __future__ import annotations

from fractions import Fraction

from .ir import CertResult, MetaVLFCert
from .rat_q import fraction_to_dict, sum_fractions


def canonical_slacks(
    gamma: Fraction,
    P: tuple[Fraction, ...],
    Q: tuple[Fraction, ...],
) -> tuple[Fraction, ...]:
    zero = Fraction(0, 1)
    return tuple(max(zero, gamma * p - q) for p, q in zip(P, Q, strict=False))


def beta_dual(
    gamma: Fraction,
    alpha: Fraction,
    P: tuple[Fraction, ...],
    Q: tuple[Fraction, ...],
) -> Fraction:
    slacks = canonical_slacks(gamma, P, Q)
    return gamma * alpha - sum_fractions(slacks)


def huffman_len(M: int, kM: int) -> Fraction:
    if M < 2 or kM < 0:
        return Fraction(0, 1)
    return Fraction(kM * M + 2 * (M - (1 << kM)), M)


def bec_vlf_unclamped(M: int, kM: int, eps: Fraction, delta: Fraction) -> Fraction:
    if M < 2 or delta >= 1:
        return Fraction(0, 1)
    num_factor = Fraction(M, 1) * (Fraction(1, 1) - eps) - Fraction(1, 1)
    inv_m1 = Fraction(1, M - 1)
    l_h = huffman_len(M, kM)
    return num_factor * inv_m1 * (l_h / (Fraction(1, 1) - delta))


def bec_vlf_optimal_time(M: int, kM: int, eps: Fraction, delta: Fraction) -> Fraction:
    if M < 2 or delta >= 1:
        return Fraction(0, 1)
    thresh = Fraction(M - 1, M)
    if eps >= thresh:
        return Fraction(0, 1)
    return bec_vlf_unclamped(M, kM, eps, delta)


def vlf_second_order_coeff(C: Fraction, C1: Fraction) -> Fraction:
    if C1 <= 0:
        return Fraction(0, 1)
    return -(C / C1)


def verify_meta_vlf(
    cert: MetaVLFCert,
    *,
    require_simplex: bool = False,
    claimed_vlf_time: Fraction | None = None,
) -> CertResult:
    """Bit-exact Python mirror of Lean `FiniteInfoCert.MetaVLF.verifyMetaVLF`."""
    alpha = Fraction(1, 1) - cert.eps
    b_dual = beta_dual(cert.gamma, alpha, cert.P, cert.Q)
    m_beta = Fraction(cert.M, 1) * b_dual
    l_h = huffman_len(cert.M, cert.kM) if cert.M >= 2 and cert.kM >= 0 else Fraction(0, 1)
    n_opt = (
        bec_vlf_optimal_time(cert.M, cert.kM, cert.eps, cert.delta)
        if cert.M >= 2 and cert.delta < 1
        else Fraction(0, 1)
    )
    n_unclamped = (
        bec_vlf_unclamped(cert.M, cert.kM, cert.eps, cert.delta)
        if cert.M >= 2 and cert.delta < 1
        else Fraction(0, 1)
    )
    coeff = vlf_second_order_coeff(cert.C, cert.C1)

    outputs = {
        "beta_dual": fraction_to_dict(b_dual),
        "m_times_beta_dual": fraction_to_dict(m_beta),
        "huffman_len": fraction_to_dict(l_h),
        "vlf_optimal_time": fraction_to_dict(n_opt),
        "vlf_unclamped_time": fraction_to_dict(n_unclamped),
        "vlf_second_order_coeff": fraction_to_dict(coeff),
    }

    if len(cert.P) != len(cert.Q) or len(cert.P) == 0:
        return CertResult("FI1", False, "invalid_alphabet_length", outputs)
    if require_simplex:
        if any(x < 0 for x in cert.P) or any(x < 0 for x in cert.Q):
            return CertResult("FI1", False, "exact_rational_simplex_or_tail_forgery", outputs)
        if sum_fractions(cert.P) != 1 or sum_fractions(cert.Q) != 1:
            return CertResult(
                "FI1",
                False,
                "exact_rational_simplex_or_tail_forgery",
                outputs,
                witness={
                    "sum_P": str(sum_fractions(cert.P)),
                    "sum_Q": str(sum_fractions(cert.Q)),
                },
            )
    if cert.gamma < 0:
        return CertResult("FI1", False, "meta_converse_dual_breach", outputs)
    if cert.M < 2 or cert.kM < 0 or not ((1 << cert.kM) <= cert.M < (1 << (cert.kM + 1))):
        return CertResult(
            "FI1",
            False,
            "bec_vlf_huffman_or_unclamped_neg",
            outputs,
            witness={"M": cert.M, "kM": cert.kM},
        )
    if not (0 <= cert.eps <= 1) or not (0 <= cert.delta < 1):
        return CertResult("FI1", False, "bec_vlf_huffman_or_unclamped_neg", outputs)
    if claimed_vlf_time is not None and (claimed_vlf_time < 0 or claimed_vlf_time != n_opt):
        return CertResult(
            "FI1",
            False,
            "bec_vlf_huffman_or_unclamped_neg",
            outputs,
            witness={
                "claimed_vlf_time": str(claimed_vlf_time),
                "exact_vlf_optimal_time": str(n_opt),
            },
        )
    if not (cert.C > 0 and cert.C1 > 0 and cert.C <= cert.C1):
        return CertResult("FI1", False, "vlf_second_order_domain_breach", outputs)
    if m_beta > 1:
        return CertResult(
            "FI1",
            False,
            "meta_converse_dual_breach",
            outputs,
            witness={"M": cert.M, "beta_dual": str(b_dual), "M_times_beta_dual": str(m_beta)},
        )

    return CertResult("FI1", True, "certified", outputs)
