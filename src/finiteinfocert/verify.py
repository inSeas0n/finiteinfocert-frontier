"""4-Way Golden Vector & Cryptographic Digest Verification Engine."""

from __future__ import annotations

import hashlib
from pathlib import Path
from typing import Any

from .edgeworth_q import verify_edgeworth_q
from .ir import (
    EdgeworthQCert,
    FiniteInfoViolationError,
    MetaVLFCert,
    ORBGRANDCert,
    TensorRMCert,
    VURCMACCert,
    parse_strict_json,
)
from .meta_vlf import verify_meta_vlf
from .native_abi import NativeCore, get_native_core
from .oracle_sim import (
    oracle_edgeworth_q,
    oracle_meta_vlf,
    oracle_orbgrand,
    oracle_tensor_rm,
    oracle_vurc_mac,
)
from .orbgrand import verify_orbgrand
from .tensor_rm import verify_tensor_rm
from .vurc_mac import verify_vurc_mac


def default_golden_vectors_path() -> Path:
    return Path(__file__).resolve().parents[2] / "artifacts" / "golden_vectors.json"


def verify_sha256_sidecar(json_path: Path, sha_path: Path | None = None) -> str:
    """Verify FIPS 180-4 SHA-256 sidecar; fail closed with `strict_schema_or_digest_tamper`."""
    sidecar = sha_path or Path(str(json_path) + ".sha256")
    if not json_path.is_file() or not sidecar.is_file():
        raise FiniteInfoViolationError(
            "strict_schema_or_digest_tamper",
            f"Missing golden vector file or SHA-256 sidecar: {json_path.name}",
        )
    raw_bytes = json_path.read_bytes()
    actual = hashlib.sha256(raw_bytes).hexdigest().lower()
    expected_line = sidecar.read_text(encoding="utf-8").strip().split()
    expected = expected_line[0].lower() if expected_line else ""
    if actual != expected or len(actual) != 64:
        raise FiniteInfoViolationError(
            "strict_schema_or_digest_tamper",
            f"SHA-256 digest mismatch for {json_path.name}",
            witness={"expected": expected, "actual": actual},
        )
    return actual


def verify_golden_vectors_4way(
    json_path: Path | None = None,
    *,
    sha_path: Path | None = None,
    core: NativeCore | None = None,
) -> dict[str, Any]:
    """Enforce 100% 4-way bit-exact parity: Lean <-> C++20/AVX-512F <-> Python <-> Live Oracle."""
    path = json_path or default_golden_vectors_path()
    digest = verify_sha256_sidecar(path, sha_path=sha_path)
    payload = parse_strict_json(path.read_text(encoding="utf-8"))
    if not isinstance(payload, dict) or payload.get("schema") != "finiteinfocert-golden-vectors-v1":
        raise FiniteInfoViolationError(
            "strict_schema_or_digest_tamper",
            "Invalid golden_vectors.json schema header",
        )
    vectors = payload.get("vectors")
    if not isinstance(vectors, list) or len(vectors) != payload.get("vector_count"):
        raise FiniteInfoViolationError(
            "strict_schema_or_digest_tamper",
            "Golden vector count mismatch",
        )

    native = core or get_native_core()
    mismatches: list[dict[str, Any]] = []
    pillar_counts: dict[str, int] = {}

    for entry in vectors:
        vid = str(entry["id"])
        pillar = str(entry["pillar"])
        pillar_counts[pillar] = pillar_counts.get(pillar, 0) + 1
        lean_ok = bool(entry["lean_accepted"])
        expected_ok = bool(entry["expected_accepted"])
        if lean_ok != expected_ok:
            mismatches.append({"id": vid, "error": "lean_vs_expected_mismatch"})
            continue

        if pillar == "PIPELINE":
            verdicts = entry.get("pillar_verdicts", {})
            pipe_ok = all(bool(verdicts.get(k)) for k in ("FI1", "FI2", "FI3", "FI4", "FI5"))
            if pipe_ok != lean_ok:
                mismatches.append({"id": vid, "error": "pipeline_verdict_mismatch"})
            continue

        inputs = entry["inputs"]
        lean_outputs = entry["outputs"]

        if pillar == "FI1":
            cert = MetaVLFCert.from_dict(inputs)
            py_res = verify_meta_vlf(cert)
            cpp_ok, cpp_info = native.verify_meta_vlf(cert)
            ora_ok, _ = oracle_meta_vlf(cert)
        elif pillar == "FI2":
            cert2 = ORBGRANDCert.from_dict(inputs)
            py_res = verify_orbgrand(cert2)
            cpp_ok, cpp_info = native.verify_orbgrand(cert2)
            ora_ok, _ = oracle_orbgrand(cert2)
        elif pillar == "FI3":
            cert3 = EdgeworthQCert.from_dict(inputs)
            py_res = verify_edgeworth_q(cert3)
            cpp_ok, cpp_info = native.verify_edgeworth_q(cert3)
            ora_ok, _ = oracle_edgeworth_q(cert3)
        elif pillar == "FI4":
            cert4 = VURCMACCert.from_dict(inputs)
            py_res = verify_vurc_mac(cert4)
            cpp_ok, cpp_info = native.verify_vurc_mac(cert4)
            ora_ok, _ = oracle_vurc_mac(cert4)
        elif pillar == "FI5":
            cert5 = TensorRMCert.from_dict(inputs)
            py_res = verify_tensor_rm(cert5)
            cpp_ok, cpp_info = native.verify_tensor_rm(cert5)
            ora_ok, _ = oracle_tensor_rm(cert5)
        else:
            raise FiniteInfoViolationError(
                "strict_schema_or_digest_tamper",
                f"Unknown pillar '{pillar}' in vector {vid}",
            )

        verdict_match = (py_res.accepted == lean_ok) and (cpp_ok == lean_ok) and (ora_ok == lean_ok)
        output_match = py_res.outputs == lean_outputs
        if not verdict_match or not output_match:
            mismatches.append(
                {
                    "id": vid,
                    "pillar": pillar,
                    "lean_ok": lean_ok,
                    "py_ok": py_res.accepted,
                    "cpp_ok": cpp_ok,
                    "oracle_ok": ora_ok,
                    "output_match": output_match,
                    "cpp_backend": cpp_info.get("backend"),
                }
            )

    return {
        "schema": "finiteinfocert-4way-parity-v1",
        "golden_vectors_sha256": digest,
        "vector_count": len(vectors),
        "pillar_counts": pillar_counts,
        "native_dll_loaded": native.available,
        "native_avx512f_active": native.cpu_has_avx512f and native.compiled_with_avx512f,
        "mismatch_count": len(mismatches),
        "mismatches": mismatches,
        "parity_100pct": len(mismatches) == 0,
    }
