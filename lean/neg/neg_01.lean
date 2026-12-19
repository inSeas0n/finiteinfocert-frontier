import FiniteInfoCert

-- Negative control 01 (BUG1a / FI1a): falsely claiming M = 4, eps = 1/4 passes meta-converse on P=(1/2,1/2), Q=(1/4,3/4).
open FiniteInfoCert

theorem neg_01_meta_converse_false_feasible :
    RatQ.le (RatQ.mul (RatQ.ofNat 4) (MetaVLF.betaDual RatQ.one MetaVLF.bug1a_alpha MetaVLF.bug1a_P MetaVLF.bug1a_Q))
      RatQ.one := by
  decide
