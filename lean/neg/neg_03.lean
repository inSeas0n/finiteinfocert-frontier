import FiniteInfoCert

-- Negative control 03 (BUG2a / FI2a): falsely claiming D = ((n-1)/n) * U_n when dropping O(n^{-1}) diagonal at n=4, E=(1,0,0,0).
open FiniteInfoCert

theorem neg_03_orbgrand_dropped_diag_false :
    RatQ.eqv (ORBGRAND.metricD ORBGRAND.bug2a_pairs (by decide))
      (RatQ.mul (ORBGRAND.uStatScale 4 (by decide)) (ORBGRAND.uStat ORBGRAND.bug2a_pairs (by decide))) := by
  decide
