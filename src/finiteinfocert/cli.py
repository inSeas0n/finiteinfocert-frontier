"""Command-line interface for FiniteInfoCert v1.0.0 (`finiteinfocert`)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .ir import FiniteInfoViolationError
from .local_anchor_audit import run_channel1_anchor_audits
from .native_abi import get_native_core
from .shim import certify_json_payload
from .verify import default_golden_vectors_path, verify_golden_vectors_4way


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="finiteinfocert",
        description="Proof-Carrying Finite-Blocklength Information Theory & Coding Certifier",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_gv = sub.add_parser("verify-golden", help="Run 4-way bit-exact parity on golden_vectors.json")
    p_gv.add_argument("--path", type=Path, default=None, help="Path to golden_vectors.json")

    p_cert = sub.add_parser("verify-cert", help="Fail-closed verification of a JSON certificate")
    p_cert.add_argument("--pillar", choices=["FI1", "FI2", "FI3", "FI4", "FI5"], required=True)
    p_cert.add_argument("--file", type=Path, required=True, help="JSON certificate file")

    sub.add_parser("audit-anchors", help="Run strictly read-only Channel-1 sibling audits")
    sub.add_parser("info", help="Print FiniteInfoCert runtime & AVX-512F capabilities")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        if args.command == "verify-golden":
            report = verify_golden_vectors_4way(args.path or default_golden_vectors_path())
            print(json.dumps(report, indent=2))
            return 0 if report["parity_100pct"] else 1
        if args.command == "verify-cert":
            raw = args.file.read_text(encoding="utf-8")
            res = certify_json_payload(args.pillar, raw)
            print(
                json.dumps(
                    {
                        "pillar": res.pillar,
                        "accepted": res.accepted,
                        "reason_code": res.reason_code,
                        "outputs": res.outputs,
                    },
                    indent=2,
                )
            )
            return 0
        if args.command == "audit-anchors":
            report = run_channel1_anchor_audits()
            print(json.dumps(report, indent=2))
            return 0 if report["all_passed"] else 1
        if args.command == "info":
            core = get_native_core()
            print(
                json.dumps(
                    {
                        "package": "finiteinfocert",
                        "version": "1.0.0",
                        "native_dll_loaded": core.available,
                        "native_abi_version": core.abi_version,
                        "cpu_has_avx512f": core.cpu_has_avx512f,
                        "compiled_with_avx512f": core.compiled_with_avx512f,
                    },
                    indent=2,
                )
            )
            return 0
    except FiniteInfoViolationError as exc:
        print(
            json.dumps(
                {
                    "accepted": False,
                    "reason_code": exc.code,
                    "message": exc.message,
                    "witness": exc.witness,
                },
                indent=2,
            ),
            file=sys.stderr,
        )
        return 1
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
