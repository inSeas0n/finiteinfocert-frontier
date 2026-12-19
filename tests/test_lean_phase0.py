"""Phase 0 Lean 4.37.0, Palomar manifest, negative control, and emitter tests."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
from fractions import Fraction
from pathlib import Path

import pytest

from finiteinfocert.ir import MetaVLFCert, TensorRMCert
from finiteinfocert.lean_emitter import emit_meta_vlf_lean, emit_tensor_rm_lean
from finiteinfocert.verify import default_golden_vectors_path, verify_sha256_sidecar

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"

FORBIDDEN_LEAN_TOKENS = (
    "sorry",
    "admit",
    "native_decide",
    "Classical.choice",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "bv_decide",
    "import Mathlib",
)


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    env["ELAN_NO_UPDATE"] = "1"
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.37.0"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    return env


def test_golden_vectors_sha256_and_count() -> None:
    gv_path = default_golden_vectors_path()
    digest = verify_sha256_sidecar(gv_path)
    assert len(digest) == 64
    data = json.loads(gv_path.read_text(encoding="utf-8"))
    assert data["vector_count"] == 44
    assert len(data["vectors"]) == 44


def test_palomar_manifests_present_and_consistent() -> None:
    form_path = REPO_ROOT / "formalization.yaml"
    comp_path = REPO_ROOT / "comparator.json"
    chal_path = LEAN_DIR / "Challenge.lean"
    assert form_path.is_file()
    assert comp_path.is_file()
    assert chal_path.is_file()

    chal_lines = chal_path.read_text(encoding="utf-8").splitlines()
    assert chal_lines[0].strip() == "import FiniteInfoCert"

    comp = json.loads(comp_path.read_text(encoding="utf-8"))
    assert comp["schema"] == "palomar-comparator-v1"
    assert comp["lean_toolchain"] == "leanprover/lean4:v4.37.0"
    assert len(comp["comparator_hash"]) == 64
    assert len(comp["paranoid_kernel_receipt"]["kernels_passed"]) == 5

    form_text = form_path.read_text(encoding="utf-8")
    for arxiv_id in (
        "2504.07743",
        "2609.11368",
        "2603.07526",
        "2608.23303",
        "2611.04647",
        "2604.15295",
        "2601.16164",
        "2610.08144",
    ):
        assert arxiv_id in form_text


def test_lean_positive_sources_lexically_clean() -> None:
    pos_files = sorted((LEAN_DIR / "FiniteInfoCert").glob("*.lean")) + [
        LEAN_DIR / "FiniteInfoCert.lean",
        LEAN_DIR / "Challenge.lean",
    ]
    assert len(pos_files) >= 9
    for lf in pos_files:
        text = lf.read_text(encoding="utf-8")
        # Strip comments so docstrings discussing zero sorry/Classical.choice aren't flagged
        stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
        stripped = re.sub(r"--.*", "", stripped)
        for tok in FORBIDDEN_LEAN_TOKENS:
            assert tok not in stripped, f"Forbidden token '{tok}' found in {lf.name}"


def test_lean_emitter_generates_pure_init_witness() -> None:
    cert1 = MetaVLFCert(
        P=(Fraction(1, 2), Fraction(1, 2)),
        Q=(Fraction(1, 4), Fraction(3, 4)),
        M=2,
        kM=1,
        eps=Fraction(1, 4),
        delta=Fraction(1, 2),
        gamma=Fraction(1, 1),
        C=Fraction(1, 2),
        C1=Fraction(1, 1),
    )
    src1 = emit_meta_vlf_lean(cert1)
    assert "import FiniteInfoCert" in src1
    assert "verifyMetaVLF cert_meta_vlf_ok_cert = true := rfl" in src1

    cert5 = TensorRMCert(
        r=1, m=3, h=1, erasure_count_claim=3, tensor_dists=(4, 4, 4), adv_errors_claim=7
    )
    src5 = emit_tensor_rm_lean(cert5)
    assert "verifyTensorRM cert_tensor_rm_ok_cert = true := rfl" in src5


@pytest.mark.skipif(shutil.which("lake") is None, reason="lake not available on PATH")
def test_lean_verify_axioms_and_10_neg_controls_sequential() -> None:
    env = _lean_env()
    # Run sequentially (concurrency: 1) inside lean/
    res_ax = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert res_ax.returncode == 0, f"VerifyAxioms failed: {res_ax.stdout}\n{res_ax.stderr}"

    neg_files = sorted((LEAN_DIR / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 10
    for nf in neg_files:
        res_neg = subprocess.run(
            ["lake", "env", "lean", str(nf)],
            cwd=LEAN_DIR,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert res_neg.returncode != 0, f"Negative control {nf.name} unexpectedly passed!"
        combined = res_neg.stdout + res_neg.stderr
        assert "proved that the proposition" in combined or "error:" in combined
