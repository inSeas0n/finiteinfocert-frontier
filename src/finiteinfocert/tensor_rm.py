"""Pillar 5 (FI5a & FI5b): Reed-Muller Plotkin/Blocked-RM & Tensor-RM Capacity + Pipeline."""

from __future__ import annotations

import math
from fractions import Fraction

from .edgeworth_q import verify_edgeworth_q
from .ir import CertResult, PipelineCert, TensorRMCert
from .meta_vlf import verify_meta_vlf
from .orbgrand import verify_orbgrand
from .rat_q import binom_sum, fraction_to_dict
from .vurc_mac import verify_vurc_mac


def rm_len(m: int) -> int:
    return 1 << m


def rm_dim(r: int, m: int) -> int:
    return binom_sum(m, r)


def rm_dist(r: int, m: int) -> int:
    return (1 << (m - r)) if r <= m else 0


def rm_rate(r: int, m: int) -> Fraction:
    return Fraction(rm_dim(r, m), rm_len(m))


def blocked_rm_rate_gap(r: int, m: int, h: int) -> Fraction:
    inner_m = max(0, m - h)
    return rm_rate(r, inner_m) - rm_rate(r, m)


def tensor_dist(ds: tuple[int, ...]) -> int:
    return math.prod(ds) if ds else 1


def tensor_max_dist(ds: tuple[int, ...]) -> int:
    return max(ds) if ds else 0


def tensor_adv_radius(ds: tuple[int, ...]) -> int:
    d_prod = tensor_dist(ds)
    d_max = tensor_max_dist(ds)
    if d_max == 0 or d_prod == 0:
        return 0
    return (d_prod - 1) // (2 * d_max)


def verify_tensor_rm(cert: TensorRMCert) -> CertResult:
    """Bit-exact Python mirror of Lean `FiniteInfoCert.TensorRM.verifyTensorRM`."""
    r_len = rm_len(cert.m) if cert.m >= 0 else 0
    r_dim = rm_dim(cert.r, cert.m) if cert.r >= 0 and cert.m >= 0 else 0
    r_dist = rm_dist(cert.r, cert.m) if cert.r >= 0 and cert.m >= 0 else 0
    r_gap = (
        blocked_rm_rate_gap(cert.r, cert.m, cert.h)
        if cert.r >= 0 and cert.m >= 0 and cert.h >= 0
        else Fraction(0, 1)
    )
    t_dist = tensor_dist(cert.tensor_dists)
    t_max = tensor_max_dist(cert.tensor_dists)
    t_rad = tensor_adv_radius(cert.tensor_dists)

    outputs = {
        "rm_len": int(r_len),
        "rm_dim": int(r_dim),
        "rm_dist": int(r_dist),
        "rm_rate_gap": fraction_to_dict(r_gap),
        "tensor_dist": int(t_dist),
        "tensor_max_dist": int(t_max),
        "tensor_adv_radius": int(t_rad),
    }

    if cert.r < 0 or cert.m < 0 or cert.h < 0 or cert.r > cert.m or cert.h > cert.m:
        return CertResult("FI5", False, "rm_erasure_uniqueness_breach", outputs)
    if cert.erasure_count_claim < 0 or not (cert.erasure_count_claim < r_dist):
        return CertResult(
            "FI5",
            False,
            "rm_erasure_uniqueness_breach",
            outputs,
            witness={
                "erasure_count_claim": cert.erasure_count_claim,
                "rm_dist": r_dist,
                "margin": r_dist - cert.erasure_count_claim,
            },
        )
    if len(cert.tensor_dists) == 0 or any(d < 1 for d in cert.tensor_dists):
        return CertResult("FI5", False, "tensor_adversarial_radius_breach", outputs)
    if cert.adv_errors_claim < 0 or not (cert.adv_errors_claim <= t_rad):
        return CertResult(
            "FI5",
            False,
            "tensor_adversarial_radius_breach",
            outputs,
            witness={
                "adv_errors_claim": cert.adv_errors_claim,
                "tensor_adv_radius": t_rad,
                "two_dmax_e": 2 * t_max * cert.adv_errors_claim,
                "tensor_dist": t_dist,
            },
        )

    return CertResult("FI5", True, "certified", outputs)


def verify_pipeline(cert: PipelineCert) -> CertResult:
    """Compositional 5-pillar certificate gate matching `verifyFiniteInfoPipeline`."""
    r1 = verify_meta_vlf(cert.c1)
    r2 = verify_orbgrand(cert.c2)
    r3 = verify_edgeworth_q(cert.c3)
    r4 = verify_vurc_mac(cert.c4)
    r5 = verify_tensor_rm(cert.c5)
    verdicts = {
        "FI1": r1.accepted,
        "FI2": r2.accepted,
        "FI3": r3.accepted,
        "FI4": r4.accepted,
        "FI5": r5.accepted,
    }
    all_ok = all(verdicts.values())
    if all_ok:
        return CertResult("PIPELINE", True, "certified", {"pillar_verdicts": verdicts})
    first_fail = next(r for r in (r1, r2, r3, r4, r5) if not r.accepted)
    return CertResult(
        "PIPELINE",
        False,
        first_fail.reason_code,
        {"pillar_verdicts": verdicts},
        witness={"failed_pillar": first_fail.pillar, **first_fail.witness},
    )
