"""Exact rational arithmetic helpers for FiniteInfoCert v1.0.0.

Zero-float trusted computing base: every rational in the verification pipeline
is represented as an exact `fractions.Fraction` or `{num: int, den: int}` pair.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

MAX_SAFE_JSON_INT: int = (1 << 53) - 1
MIN_SAFE_JSON_INT: int = -MAX_SAFE_JSON_INT


class RationalSchemaError(ValueError):
    """Raised when an input violates exact-rational or strict JSON invariants."""


def check_exact_int(value: Any, *, field: str = "value", check_json_safe: bool = True) -> int:
    """Validate that `value` is a genuine Python `int` (not `bool` or `float`)."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise RationalSchemaError(f"{field}: expected exact int, got {type(value).__name__}")
    if check_json_safe and not (MIN_SAFE_JSON_INT <= value <= MAX_SAFE_JSON_INT):
        raise RationalSchemaError(
            f"{field}: integer {value} breaches IEEE-754 2^53-1 safe JSON boundary"
        )
    return value


def parse_exact_fraction(
    value: Any,
    *,
    field: str = "value",
    check_json_safe: bool = True,
) -> Fraction:
    """Parse an exact `Fraction` from `Fraction`, `int`, or `{'num': int, 'den': int}`.

    Strictly rejects `float`, `bool`, strings, NaN/Inf, unknown keys, and `den <= 0`.
    """
    if isinstance(value, Fraction):
        if check_json_safe and (
            not (MIN_SAFE_JSON_INT <= value.numerator <= MAX_SAFE_JSON_INT)
            or not (1 <= value.denominator <= MAX_SAFE_JSON_INT)
        ):
            raise RationalSchemaError(f"{field}: Fraction components exceed 2^53-1 safe boundary")
        return value
    if isinstance(value, bool):
        raise RationalSchemaError(f"{field}: bool is not a valid exact rational")
    if isinstance(value, int):
        check_exact_int(value, field=field, check_json_safe=check_json_safe)
        return Fraction(value, 1)
    if isinstance(value, dict):
        keys = set(value.keys())
        if keys != {"num", "den"}:
            raise RationalSchemaError(
                f"{field}: rational object must have exact keys "
                f"{{'num', 'den'}}, got {sorted(keys)}"
            )
        num = check_exact_int(value["num"], field=f"{field}.num", check_json_safe=check_json_safe)
        den = check_exact_int(value["den"], field=f"{field}.den", check_json_safe=check_json_safe)
        if den <= 0:
            raise RationalSchemaError(f"{field}.den must be > 0, got {den}")
        return Fraction(num, den)
    raise RationalSchemaError(
        f"{field}: expected exact int, Fraction, or {{'num','den'}}, got {type(value).__name__}"
    )


def fraction_to_dict(q: Fraction) -> dict[str, int]:
    """Serialize a canonical reduced `Fraction` to `{'num': int, 'den': int}`."""
    return {"num": int(q.numerator), "den": int(q.denominator)}


def rat_list(
    values: Any, *, field: str = "list", check_json_safe: bool = True
) -> tuple[Fraction, ...]:
    """Parse a non-string sequence of exact rationals into an immutable tuple."""
    if not isinstance(values, (list, tuple)):
        raise RationalSchemaError(f"{field}: expected list/tuple, got {type(values).__name__}")
    return tuple(
        parse_exact_fraction(v, field=f"{field}[{i}]", check_json_safe=check_json_safe)
        for i, v in enumerate(values)
    )


def binom(n: int, k: int) -> int:
    """Exact binomial coefficient C(n, k) matching Lean `RatQ.binom`."""
    if k < 0 or n < 0 or k > n:
        return 0
    return math.comb(n, k)


def binom_sum(n: int, r: int) -> int:
    """Exact prefix binomial sum sum_{k=0}^{r} C(n, k) matching Lean `RatQ.binomSum`."""
    if r < 0 or n < 0:
        return 0
    return sum(math.comb(n, k) for k in range(min(r, n) + 1))


def sum_fractions(xs: tuple[Fraction, ...] | list[Fraction]) -> Fraction:
    """Exact sum of a sequence of `Fraction`s (0 on empty)."""
    acc = Fraction(0, 1)
    for x in xs:
        acc += x
    return acc
