import FiniteInfoCert

-- Negative control 06 (BUG3b / FI3b): falsely claiming classical Edgeworth factor E_3(-5/2; 77/100) >= 0.
open FiniteInfoCert

theorem neg_06_edgeworth_negative_tail_false :
    RatQ.le RatQ.zero (EdgeworthQ.edgeworthE3 ⟨-5, 2, by decide⟩ ⟨77, 100, by decide⟩) := by
  decide
