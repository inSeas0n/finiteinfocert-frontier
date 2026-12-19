"""Pillar 4 (FI4a & FI4b): VURC Multi-Shell Packing & Gaussian-MAC SIC SINR."""

from __future__ import annotations

from fractions import Fraction

from .ir import CertResult, VURCMACCert
from .rat_q import fraction_to_dict, sum_fractions


def norm_sq(v: tuple[Fraction, ...]) -> Fraction:
    return sum_fractions([c * c for c in v])


def dist_sq(x: tuple[Fraction, ...], y: tuple[Fraction, ...]) -> Fraction:
    return sum_fractions([(a - b) * (a - b) for a, b in zip(x, y, strict=False)])


def mac_sic_sinr(sig: Fraction, sigma2: Fraction, interf: Fraction) -> Fraction:
    denom = sigma2 + interf
    if denom <= 0:
        return Fraction(0, 1)
    return sig / denom


def single_user_snr(sig: Fraction, sigma2: Fraction) -> Fraction:
    if sigma2 <= 0:
        return Fraction(0, 1)
    return sig / sigma2


def check_quadratic_convexity(
    lam: Fraction,
    u: tuple[Fraction, ...],
    v: tuple[Fraction, ...],
) -> bool:
    if len(u) != len(v) or not (0 <= lam <= 1):
        return False
    comb = tuple(lam * a + (Fraction(1, 1) - lam) * b for a, b in zip(u, v, strict=True))
    return norm_sq(comb) <= lam * norm_sq(u) + (Fraction(1, 1) - lam) * norm_sq(v)


def verify_vurc_mac(
    cert: VURCMACCert,
    *,
    claimed_sinr: Fraction | None = None,
) -> CertResult:
    """Bit-exact Python mirror of Lean `FiniteInfoCert.VURCMAC.verifyVURCMAC`."""
    nx = norm_sq(cert.x)
    ny = norm_sq(cert.y)
    dsq = dist_sq(cert.x, cert.y)
    n_vurc = cert.outer_count + sum(cert.inner_counts)
    sinr = mac_sic_sinr(cert.sig, cert.sigma2, cert.interf)
    snr = single_user_snr(cert.sig, cert.sigma2)

    outputs = {
        "norm_sq_x": fraction_to_dict(nx),
        "norm_sq_y": fraction_to_dict(ny),
        "dist_sq": fraction_to_dict(dsq),
        "n_vurc": int(n_vurc),
        "mac_sinr": fraction_to_dict(sinr),
        "single_user_snr": fraction_to_dict(snr),
    }

    if len(cert.x) == 0 or len(cert.x) != len(cert.y):
        return CertResult("FI4", False, "vurc_intershell_collision", outputs)
    if cert.r2 < 0 or cert.d <= 0 or (cert.r2 + cert.d > cert.r1):
        return CertResult(
            "FI4",
            False,
            "vurc_intershell_collision",
            outputs,
            witness={"dist_sq": str(dsq), "d_sq": str(cert.d * cert.d)},
        )
    if nx != cert.r1 * cert.r1 or ny != cert.r2 * cert.r2 or dsq < cert.d * cert.d:
        return CertResult(
            "FI4",
            False,
            "vurc_intershell_collision",
            outputs,
            witness={"dist_sq": str(dsq), "d_sq": str(cert.d * cert.d)},
        )
    if any(c < 0 for c in cert.inner_counts) or sum(cert.inner_counts) < 1:
        return CertResult("FI4", False, "vurc_multishell_no_inner_gain", outputs)
    if cert.sig <= 0 or cert.sigma2 <= 0 or cert.interf <= 0:
        return CertResult(
            "FI4",
            False,
            "mac_sic_interference_omitted",
            outputs,
            witness={"mac_sinr": str(sinr), "single_user_snr": str(snr)},
        )
    if claimed_sinr is not None and claimed_sinr > sinr:
        return CertResult(
            "FI4",
            False,
            "mac_sic_interference_omitted",
            outputs,
            witness={"claimed_sinr": str(claimed_sinr), "exact_mac_sinr": str(sinr)},
        )

    return CertResult("FI4", True, "certified", outputs)
