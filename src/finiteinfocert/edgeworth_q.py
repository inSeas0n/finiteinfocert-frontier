"""Pillar 3 (FI3a & FI3b): q-Deformed Edgeworth Skewness Absorption & Nonnegative Cutoff."""

from __future__ import annotations

from fractions import Fraction

from .ir import CertResult, EdgeworthQCert
from .rat_q import fraction_to_dict


def dynamic_delta(n: int, alpha: Fraction) -> Fraction:
    return alpha * Fraction(1, n)


def q_shift(alpha: Fraction, V: Fraction, z: Fraction) -> Fraction:
    return alpha * V * Fraction(1, 2) * (z * z - Fraction(1, 1))


def cf_skew_shift(T: Fraction, V: Fraction, z: Fraction) -> Fraction:
    if V <= 0:
        return Fraction(0, 1)
    return (T / (Fraction(6, 1) * V)) * (z * z - Fraction(1, 1))


def alpha_optimal(T: Fraction, V: Fraction) -> Fraction:
    if V <= 0:
        return Fraction(0, 1)
    return T / (Fraction(3, 1) * V * V)


def edgeworth_e3(z: Fraction, c: Fraction) -> Fraction:
    return Fraction(1, 1) + c * Fraction(1, 6) * (z * z * z - Fraction(3, 1) * z)


def q_deformed_weight(delta: Fraction, u: Fraction) -> Fraction:
    return max(Fraction(0, 1), Fraction(1, 1) + delta * u)


def verify_edgeworth_q(cert: EdgeworthQCert) -> CertResult:
    """Bit-exact Python mirror of Lean `FiniteInfoCert.EdgeworthQ.verifyEdgeworthQ`."""
    qs = q_shift(cert.alpha, cert.V, cert.z)
    cfs = cf_skew_shift(cert.T, cert.V, cert.z) if cert.V > 0 else Fraction(0, 1)
    e3 = edgeworth_e3(cert.z, cert.c)
    qw = (
        cert.phi * q_deformed_weight(dynamic_delta(cert.n, cert.alpha), cert.u)
        if cert.n > 0
        else Fraction(0, 1)
    )

    outputs = {
        "q_shift": fraction_to_dict(qs),
        "cf_skew_shift": fraction_to_dict(cfs),
        "edgeworth_e3": fraction_to_dict(e3),
        "q_weighted_density": fraction_to_dict(qw),
    }

    if cert.n < 1 or cert.V <= 0 or cert.phi < 0:
        return CertResult("FI3", False, "edgeworth_domain_breach", outputs)
    if Fraction(3, 1) * cert.alpha * cert.V * cert.V != cert.T:
        return CertResult(
            "FI3",
            False,
            "edgeworth_q_alpha_mismatch",
            outputs,
            witness={
                "q_shift_minus_cf_skew": str(qs - cfs),
                "expected_alpha": str(alpha_optimal(cert.T, cert.V)),
                "provided_alpha": str(cert.alpha),
            },
        )
    if e3 < 0:
        return CertResult(
            "FI3",
            False,
            "edgeworth_negative_tail_density",
            outputs,
            witness={"edgeworth_e3": str(e3), "q_weighted_density": str(qw)},
        )

    return CertResult("FI3", True, "certified", outputs)
