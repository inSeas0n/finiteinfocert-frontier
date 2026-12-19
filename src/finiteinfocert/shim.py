"""Law 5A1 zero-change drop-in guards (`@finiteinfo_guard` & `CertifiedBlocklengthGuard`).

Enforces fail-closed certification of finite-blocklength meta-converse, BEC VLF,
ORBGRAND, q-deformed Edgeworth, VURC/MAC, and Blocked/Tensor Reed-Muller payloads
before any downstream coding/channel call executes.
"""

from __future__ import annotations

import functools
from collections.abc import Callable
from fractions import Fraction
from typing import Any, ParamSpec, TypeVar

from .edgeworth_q import verify_edgeworth_q
from .ir import (
    CertResult,
    EdgeworthQCert,
    FiniteInfoViolationError,
    MetaVLFCert,
    ORBGRANDCert,
    PipelineCert,
    TensorRMCert,
    VURCMACCert,
    parse_strict_json,
)
from .meta_vlf import verify_meta_vlf
from .orbgrand import verify_orbgrand
from .rat_q import parse_exact_fraction
from .tensor_rm import verify_pipeline, verify_tensor_rm
from .vurc_mac import verify_vurc_mac

P = ParamSpec("P")
R = TypeVar("R")


def certify_meta_vlf(
    cert: MetaVLFCert | dict[str, Any],
    *,
    require_simplex: bool = False,
    claimed_vlf_time: Any = None,
) -> CertResult:
    parsed = cert if isinstance(cert, MetaVLFCert) else MetaVLFCert.from_dict(cert)
    claimed = (
        None
        if claimed_vlf_time is None
        else parse_exact_fraction(claimed_vlf_time, field="claimed_vlf_time")
    )
    res = verify_meta_vlf(parsed, require_simplex=require_simplex, claimed_vlf_time=claimed)
    if not res.accepted:
        raise FiniteInfoViolationError(
            res.reason_code,
            f"FI1 certification rejected ({res.reason_code})",
            witness=res.witness,
        )
    return res


def certify_orbgrand(
    cert: ORBGRANDCert | dict[str, Any],
    *,
    claimed_metric_d: Any = None,
) -> CertResult:
    parsed = cert if isinstance(cert, ORBGRANDCert) else ORBGRANDCert.from_dict(cert)
    claimed = (
        None
        if claimed_metric_d is None
        else parse_exact_fraction(claimed_metric_d, field="claimed_metric_d")
    )
    res = verify_orbgrand(parsed, claimed_metric_d=claimed)
    if not res.accepted:
        raise FiniteInfoViolationError(
            res.reason_code,
            f"FI2 certification rejected ({res.reason_code})",
            witness=res.witness,
        )
    return res


def certify_edgeworth_q(cert: EdgeworthQCert | dict[str, Any]) -> CertResult:
    parsed = cert if isinstance(cert, EdgeworthQCert) else EdgeworthQCert.from_dict(cert)
    res = verify_edgeworth_q(parsed)
    if not res.accepted:
        raise FiniteInfoViolationError(
            res.reason_code,
            f"FI3 certification rejected ({res.reason_code})",
            witness=res.witness,
        )
    return res


def certify_vurc_mac(
    cert: VURCMACCert | dict[str, Any],
    *,
    claimed_sinr: Any = None,
) -> CertResult:
    parsed = cert if isinstance(cert, VURCMACCert) else VURCMACCert.from_dict(cert)
    claimed = (
        None if claimed_sinr is None else parse_exact_fraction(claimed_sinr, field="claimed_sinr")
    )
    res = verify_vurc_mac(parsed, claimed_sinr=claimed)
    if not res.accepted:
        raise FiniteInfoViolationError(
            res.reason_code,
            f"FI4 certification rejected ({res.reason_code})",
            witness=res.witness,
        )
    return res


def certify_tensor_rm(cert: TensorRMCert | dict[str, Any]) -> CertResult:
    parsed = cert if isinstance(cert, TensorRMCert) else TensorRMCert.from_dict(cert)
    res = verify_tensor_rm(parsed)
    if not res.accepted:
        raise FiniteInfoViolationError(
            res.reason_code,
            f"FI5 certification rejected ({res.reason_code})",
            witness=res.witness,
        )
    return res


def certify_pipeline(cert: PipelineCert) -> CertResult:
    res = verify_pipeline(cert)
    if not res.accepted:
        raise FiniteInfoViolationError(
            res.reason_code,
            f"5-pillar pipeline certification rejected ({res.reason_code})",
            witness=res.witness,
        )
    return res


def certify_json_payload(pillar: str, raw_json: str) -> CertResult:
    """Parse strict JSON (no floats, no NaN/Inf, no unknown keys) and certify fail-closed."""
    data = parse_strict_json(raw_json)
    if pillar == "FI1":
        return certify_meta_vlf(data, require_simplex=True)
    if pillar == "FI2":
        return certify_orbgrand(data)
    if pillar == "FI3":
        return certify_edgeworth_q(data)
    if pillar == "FI4":
        return certify_vurc_mac(data)
    if pillar == "FI5":
        return certify_tensor_rm(data)
    raise FiniteInfoViolationError(
        "strict_schema_or_digest_tamper",
        f"Unsupported pillar '{pillar}'",
    )


class CertifiedBlocklengthGuard:
    """Law 5A1 drop-in guard tracking certified vs. fail-closed blocked evaluations."""

    def __init__(self, *, require_simplex: bool = False) -> None:
        self.require_simplex = require_simplex
        self.accepted_count = 0
        self.rejected_count = 0
        self.last_result: CertResult | None = None

    def check(
        self,
        pillar: str,
        cert: Any,
        *,
        claimed_vlf_time: Fraction | None = None,
        claimed_metric_d: Fraction | None = None,
        claimed_sinr: Fraction | None = None,
    ) -> CertResult:
        try:
            if pillar == "FI1":
                res = certify_meta_vlf(
                    cert,
                    require_simplex=self.require_simplex,
                    claimed_vlf_time=claimed_vlf_time,
                )
            elif pillar == "FI2":
                res = certify_orbgrand(cert, claimed_metric_d=claimed_metric_d)
            elif pillar == "FI3":
                res = certify_edgeworth_q(cert)
            elif pillar == "FI4":
                res = certify_vurc_mac(cert, claimed_sinr=claimed_sinr)
            elif pillar == "FI5":
                res = certify_tensor_rm(cert)
            elif pillar == "PIPELINE":
                res = certify_pipeline(cert)
            else:
                raise FiniteInfoViolationError(
                    "strict_schema_or_digest_tamper",
                    f"Unknown pillar '{pillar}'",
                )
        except FiniteInfoViolationError:
            self.rejected_count += 1
            raise
        self.accepted_count += 1
        self.last_result = res
        return res

    def __enter__(self) -> CertifiedBlocklengthGuard:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> bool:
        return False


def finiteinfo_guard(
    pillar: str,
    *,
    cert_arg: str = "cert",
    require_simplex: bool = False,
) -> Callable[[Callable[P, R]], Callable[P, R]]:
    """Zero-change decorator gating any coding/channel function behind exact certification."""
    guard = CertifiedBlocklengthGuard(require_simplex=require_simplex)

    def decorator(fn: Callable[P, R]) -> Callable[P, R]:
        @functools.wraps(fn)
        def wrapper(*args: P.args, **kwargs: P.kwargs) -> R:
            if cert_arg in kwargs:
                cert_val = kwargs[cert_arg]
            elif args:
                cert_val = args[0]
            else:
                raise FiniteInfoViolationError(
                    "strict_schema_or_digest_tamper",
                    f"Missing required certificate argument '{cert_arg}'",
                )
            guard.check(pillar, cert_val)
            return fn(*args, **kwargs)

        return wrapper

    return decorator
