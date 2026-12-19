import FiniteInfoCert

-- Negative control 05 (BUG3a / FI3a): falsely claiming alpha = T/(6V^2) = 1/2 absorbs third-order skewness at V=2, T=12, z=3.
open FiniteInfoCert

theorem neg_05_edgeworth_wrong_alpha_false :
    RatQ.eqv (EdgeworthQ.qShift ⟨1, 2, by decide⟩ (RatQ.ofNat 2) (RatQ.ofNat 3))
      (EdgeworthQ.cfSkewShift (RatQ.ofNat 12) (RatQ.ofNat 2) (RatQ.ofNat 3) (by decide)) := by
  decide
