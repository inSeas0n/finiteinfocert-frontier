import FiniteInfoCert

-- Negative control 04 (BUG2b / FI2b): falsely claiming miscalibrated p_k = 3/5 satisfies strict barrier mu < 1/4.
open FiniteInfoCert

theorem neg_04_orbgrand_miscalibrated_false_lt_quarter :
    RatQ.lt (ORBGRAND.metricExpectation ORBGRAND.bug2b_u ORBGRAND.bug2b_p (by decide)) ⟨1, 4, by decide⟩ := by
  decide
