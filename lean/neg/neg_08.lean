import FiniteInfoCert

-- Negative control 08 (BUG4b / FI4b): falsely claiming user-1 MAC SIC SINR equals single-user SNR at h1=h2=P1=P2=sigma2=1.
open FiniteInfoCert

theorem neg_08_mac_sic_dropped_interf_false :
    RatQ.eqv (VURCMAC.macSicSinr RatQ.one RatQ.one RatQ.one (by decide))
      (VURCMAC.singleUserSnr RatQ.one RatQ.one (by decide)) := by
  decide
