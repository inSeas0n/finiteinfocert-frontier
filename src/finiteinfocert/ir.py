"""Strict typed IR dataclasses and fail-closed schema validation for FiniteInfoCert."""

from __future__ import annotations

import json
import math
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

from .rat_q import RationalSchemaError, check_exact_int, parse_exact_fraction, rat_list


class FiniteInfoViolationError(ValueError):
    """Fail-closed exception raised by Law 5A1 shims and strict verifiers."""

    def __init__(self, code: str, message: str, *, witness: dict[str, Any] | None = None) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message
        self.witness = witness or {}


def _check_exact_keys(data: Any, expected: set[str], *, context: str) -> dict[str, Any]:
    if not isinstance(data, dict):
        raise FiniteInfoViolationError(
            "strict_schema_or_digest_tamper",
            f"{context}: expected JSON object, got {type(data).__name__}",
        )
    actual = set(data.keys())
    unknown = actual - expected
    missing = expected - actual
    if unknown or missing:
        raise FiniteInfoViolationError(
            "strict_schema_or_digest_tamper",
            (
                f"{context}: schema key mismatch "
                f"(unknown={sorted(unknown)}, missing={sorted(missing)})"
            ),
            witness={"unknown_keys": sorted(unknown), "missing_keys": sorted(missing)},
        )
    return data


def _reject_nonfinite_constant(token: str) -> Any:
    raise FiniteInfoViolationError(
        "strict_schema_or_digest_tamper",
        f"Non-finite JSON constant '{token}' rejected fail-closed",
        witness={"constant": token},
    )


def _reject_float_in_strict_json(raw: str) -> Any:
    val = float(raw)
    if not math.isfinite(val):
        raise FiniteInfoViolationError(
            "strict_schema_or_digest_tamper",
            f"Non-finite float '{raw}' rejected fail-closed",
        )
    raise FiniteInfoViolationError(
        "exact_rational_simplex_or_tail_forgery",
        f"Floating-point literal '{raw}' rejected in exact-rational TCB; pass {{'num','den'}}",
        witness={"raw_float": raw},
    )


def parse_strict_json(raw_text: str) -> Any:
    """Parse JSON rejecting NaN/Infinity and floating-point literals in exact TCB payloads."""
    try:
        return json.loads(
            raw_text,
            parse_constant=_reject_nonfinite_constant,
            parse_float=_reject_float_in_strict_json,
        )
    except FiniteInfoViolationError:
        raise
    except json.JSONDecodeError as exc:
        raise FiniteInfoViolationError(
            "strict_schema_or_digest_tamper",
            f"Malformed JSON payload: {exc}",
        ) from exc


@dataclass(frozen=True)
class CertResult:
    """Structured result emitted by every pillar verifier."""

    pillar: str
    accepted: bool
    reason_code: str
    outputs: dict[str, Any] = field(default_factory=dict)
    witness: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class MetaVLFCert:
    P: tuple[Fraction, ...]
    Q: tuple[Fraction, ...]
    M: int
    kM: int
    eps: Fraction
    delta: Fraction
    gamma: Fraction
    C: Fraction
    C1: Fraction

    @classmethod
    def from_dict(cls, data: dict[str, Any], *, check_json_safe: bool = True) -> MetaVLFCert:
        obj = _check_exact_keys(
            data,
            {"P", "Q", "M", "kM", "eps", "delta", "gamma", "C", "C1"},
            context="MetaVLFCert",
        )
        try:
            return cls(
                P=rat_list(obj["P"], field="P", check_json_safe=check_json_safe),
                Q=rat_list(obj["Q"], field="Q", check_json_safe=check_json_safe),
                M=check_exact_int(obj["M"], field="M", check_json_safe=check_json_safe),
                kM=check_exact_int(obj["kM"], field="kM", check_json_safe=check_json_safe),
                eps=parse_exact_fraction(obj["eps"], field="eps", check_json_safe=check_json_safe),
                delta=parse_exact_fraction(
                    obj["delta"], field="delta", check_json_safe=check_json_safe
                ),
                gamma=parse_exact_fraction(
                    obj["gamma"], field="gamma", check_json_safe=check_json_safe
                ),
                C=parse_exact_fraction(obj["C"], field="C", check_json_safe=check_json_safe),
                C1=parse_exact_fraction(obj["C1"], field="C1", check_json_safe=check_json_safe),
            )
        except RationalSchemaError as exc:
            raise FiniteInfoViolationError("strict_schema_or_digest_tamper", str(exc)) from exc


@dataclass(frozen=True)
class ORBGRANDCert:
    pairs: tuple[tuple[int, int], ...]
    M: int
    p_comp: Fraction
    u: tuple[Fraction, ...]
    p: tuple[Fraction, ...]

    @classmethod
    def from_dict(cls, data: dict[str, Any], *, check_json_safe: bool = True) -> ORBGRANDCert:
        obj = _check_exact_keys(
            data,
            {"pairs", "M", "p_comp", "u", "p"},
            context="ORBGRANDCert",
        )
        try:
            raw_pairs = obj["pairs"]
            if not isinstance(raw_pairs, (list, tuple)):
                raise RationalSchemaError("pairs: expected list/tuple of [lambda, err]")
            parsed_pairs: list[tuple[int, int]] = []
            for idx, item in enumerate(raw_pairs):
                if not isinstance(item, (list, tuple)) or len(item) != 2:
                    raise RationalSchemaError(f"pairs[{idx}]: expected 2-element [lambda, err]")
                lam = check_exact_int(
                    item[0], field=f"pairs[{idx}][0]", check_json_safe=check_json_safe
                )
                err = check_exact_int(
                    item[1], field=f"pairs[{idx}][1]", check_json_safe=check_json_safe
                )
                parsed_pairs.append((lam, err))
            return cls(
                pairs=tuple(parsed_pairs),
                M=check_exact_int(obj["M"], field="M", check_json_safe=check_json_safe),
                p_comp=parse_exact_fraction(
                    obj["p_comp"], field="p_comp", check_json_safe=check_json_safe
                ),
                u=rat_list(obj["u"], field="u", check_json_safe=check_json_safe),
                p=rat_list(obj["p"], field="p", check_json_safe=check_json_safe),
            )
        except RationalSchemaError as exc:
            raise FiniteInfoViolationError("strict_schema_or_digest_tamper", str(exc)) from exc


@dataclass(frozen=True)
class EdgeworthQCert:
    n: int
    V: Fraction
    T: Fraction
    alpha: Fraction
    z: Fraction
    c: Fraction
    phi: Fraction
    u: Fraction

    @classmethod
    def from_dict(cls, data: dict[str, Any], *, check_json_safe: bool = True) -> EdgeworthQCert:
        obj = _check_exact_keys(
            data,
            {"n", "V", "T", "alpha", "z", "c", "phi", "u"},
            context="EdgeworthQCert",
        )
        try:
            return cls(
                n=check_exact_int(obj["n"], field="n", check_json_safe=check_json_safe),
                V=parse_exact_fraction(obj["V"], field="V", check_json_safe=check_json_safe),
                T=parse_exact_fraction(obj["T"], field="T", check_json_safe=check_json_safe),
                alpha=parse_exact_fraction(
                    obj["alpha"], field="alpha", check_json_safe=check_json_safe
                ),
                z=parse_exact_fraction(obj["z"], field="z", check_json_safe=check_json_safe),
                c=parse_exact_fraction(obj["c"], field="c", check_json_safe=check_json_safe),
                phi=parse_exact_fraction(obj["phi"], field="phi", check_json_safe=check_json_safe),
                u=parse_exact_fraction(obj["u"], field="u", check_json_safe=check_json_safe),
            )
        except RationalSchemaError as exc:
            raise FiniteInfoViolationError("strict_schema_or_digest_tamper", str(exc)) from exc


@dataclass(frozen=True)
class VURCMACCert:
    x: tuple[Fraction, ...]
    y: tuple[Fraction, ...]
    r1: Fraction
    r2: Fraction
    d: Fraction
    outer_count: int
    inner_counts: tuple[int, ...]
    sig: Fraction
    sigma2: Fraction
    interf: Fraction

    @classmethod
    def from_dict(cls, data: dict[str, Any], *, check_json_safe: bool = True) -> VURCMACCert:
        obj = _check_exact_keys(
            data,
            {"x", "y", "r1", "r2", "d", "outer_count", "inner_counts", "sig", "sigma2", "interf"},
            context="VURCMACCert",
        )
        try:
            raw_inner = obj["inner_counts"]
            if not isinstance(raw_inner, (list, tuple)):
                raise RationalSchemaError("inner_counts: expected list/tuple of ints")
            inner_tuple = tuple(
                check_exact_int(v, field=f"inner_counts[{i}]", check_json_safe=check_json_safe)
                for i, v in enumerate(raw_inner)
            )
            return cls(
                x=rat_list(obj["x"], field="x", check_json_safe=check_json_safe),
                y=rat_list(obj["y"], field="y", check_json_safe=check_json_safe),
                r1=parse_exact_fraction(obj["r1"], field="r1", check_json_safe=check_json_safe),
                r2=parse_exact_fraction(obj["r2"], field="r2", check_json_safe=check_json_safe),
                d=parse_exact_fraction(obj["d"], field="d", check_json_safe=check_json_safe),
                outer_count=check_exact_int(
                    obj["outer_count"], field="outer_count", check_json_safe=check_json_safe
                ),
                inner_counts=inner_tuple,
                sig=parse_exact_fraction(obj["sig"], field="sig", check_json_safe=check_json_safe),
                sigma2=parse_exact_fraction(
                    obj["sigma2"], field="sigma2", check_json_safe=check_json_safe
                ),
                interf=parse_exact_fraction(
                    obj["interf"], field="interf", check_json_safe=check_json_safe
                ),
            )
        except RationalSchemaError as exc:
            raise FiniteInfoViolationError("strict_schema_or_digest_tamper", str(exc)) from exc


@dataclass(frozen=True)
class TensorRMCert:
    r: int
    m: int
    h: int
    erasure_count_claim: int
    tensor_dists: tuple[int, ...]
    adv_errors_claim: int

    @classmethod
    def from_dict(cls, data: dict[str, Any], *, check_json_safe: bool = True) -> TensorRMCert:
        obj = _check_exact_keys(
            data,
            {"r", "m", "h", "erasure_count_claim", "tensor_dists", "adv_errors_claim"},
            context="TensorRMCert",
        )
        try:
            raw_ds = obj["tensor_dists"]
            if not isinstance(raw_ds, (list, tuple)):
                raise RationalSchemaError("tensor_dists: expected list/tuple of ints")
            ds_tuple = tuple(
                check_exact_int(v, field=f"tensor_dists[{i}]", check_json_safe=check_json_safe)
                for i, v in enumerate(raw_ds)
            )
            return cls(
                r=check_exact_int(obj["r"], field="r", check_json_safe=check_json_safe),
                m=check_exact_int(obj["m"], field="m", check_json_safe=check_json_safe),
                h=check_exact_int(obj["h"], field="h", check_json_safe=check_json_safe),
                erasure_count_claim=check_exact_int(
                    obj["erasure_count_claim"],
                    field="erasure_count_claim",
                    check_json_safe=check_json_safe,
                ),
                tensor_dists=ds_tuple,
                adv_errors_claim=check_exact_int(
                    obj["adv_errors_claim"],
                    field="adv_errors_claim",
                    check_json_safe=check_json_safe,
                ),
            )
        except RationalSchemaError as exc:
            raise FiniteInfoViolationError("strict_schema_or_digest_tamper", str(exc)) from exc


@dataclass(frozen=True)
class PipelineCert:
    c1: MetaVLFCert
    c2: ORBGRANDCert
    c3: EdgeworthQCert
    c4: VURCMACCert
    c5: TensorRMCert
