import FiniteInfoCert

-- Negative control 02 (BUG1b / FI1b): falsely claiming unclamped BEC VLF stopping time at M=3, eps=3/4, delta=1/2 is nonnegative.
open FiniteInfoCert

theorem neg_02_bec_vlf_unclamped_false_nonneg :
    RatQ.le RatQ.zero (MetaVLF.becVlfUnclamped 3 1 (by decide) ⟨3, 4, by decide⟩ ⟨1, 2, by decide⟩ (by decide)) := by
  decide
