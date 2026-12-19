import FiniteInfoCert

-- Negative control 07 (BUG4a / FI4a): falsely claiming concentric shells A1=2, A2=3/2 satisfy ||x-y||^2 >= 1.
open FiniteInfoCert

theorem neg_07_vurc_subdistance_shell_false :
    RatQ.le (RatQ.sq RatQ.one) (distSqRatQ VURCMAC.bug4a_x VURCMAC.bug4a_y) := by
  decide
