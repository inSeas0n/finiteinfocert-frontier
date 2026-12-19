import FiniteInfoCert.RatQ
import FiniteInfoCert.MetaVLF
import FiniteInfoCert.ORBGRAND
import FiniteInfoCert.EdgeworthQ
import FiniteInfoCert.VURCMAC
import FiniteInfoCert.TensorRM

namespace FiniteInfoCert.GoldenVectors

open FiniteInfoCert
open FiniteInfoCert.MetaVLF
open FiniteInfoCert.ORBGRAND
open FiniteInfoCert.EdgeworthQ
open FiniteInfoCert.VURCMAC
open FiniteInfoCert.TensorRM

/-! ### Canonical Reduced Rational Helper for Cross-Language Bit-Exact Parity -/

def reduceRatQ (r : RatQ) : Int × Nat :=
  if r.num = 0 then (0, 1)
  else
    let g := Nat.gcd r.num.natAbs r.den
    let g' := if g = 0 then 1 else g
    (r.num / (g' : Int), r.den / g')

/-! ### Pillar 1 Golden Vectors (9 vectors: FI1a, FI1b, BUG1a, BUG1b) -/

structure MetaVLFVector where
  id : String
  law : String
  expected : Bool
  cert : MetaVLFCert

def metaVlfVectors : List MetaVLFVector := [
  { id := "GV-FI1A-01", law := "FI1a", expected := true, cert := {
      P := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
      Q := [⟨1, 4, by decide⟩, ⟨3, 4, by decide⟩],
      M := 2, kM := 1, eps := ⟨1, 4, by decide⟩, delta := ⟨1, 2, by decide⟩,
      gamma := RatQ.one, C := ⟨1, 2, by decide⟩, C1 := RatQ.one } },
  { id := "GV-FI1A-02", law := "FI1a", expected := true, cert := {
      P := [⟨3, 5, by decide⟩, ⟨2, 5, by decide⟩],
      Q := [⟨1, 5, by decide⟩, ⟨4, 5, by decide⟩],
      M := 2, kM := 1, eps := ⟨1, 5, by decide⟩, delta := ⟨1, 4, by decide⟩,
      gamma := RatQ.one, C := ⟨3, 4, by decide⟩, C1 := RatQ.one } },
  { id := "GV-FI1A-03", law := "FI1a", expected := true, cert := {
      P := [⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩],
      Q := [⟨1, 8, by decide⟩, ⟨1, 8, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 2, by decide⟩],
      M := 2, kM := 1, eps := ⟨1, 4, by decide⟩, delta := ⟨1, 3, by decide⟩,
      gamma := RatQ.one, C := ⟨2, 3, by decide⟩, C1 := RatQ.one } },
  { id := "GV-FI1B-04", law := "FI1b", expected := true, cert := {
      P := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
      Q := [⟨1, 6, by decide⟩, ⟨5, 6, by decide⟩],
      M := 3, kM := 1, eps := ⟨1, 3, by decide⟩, delta := ⟨1, 2, by decide⟩,
      gamma := RatQ.one, C := ⟨1, 2, by decide⟩, C1 := RatQ.one } },
  { id := "GV-FI1B-05", law := "FI1b", expected := true, cert := {
      P := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
      Q := [⟨1, 6, by decide⟩, ⟨5, 6, by decide⟩],
      M := 3, kM := 1, eps := ⟨3, 4, by decide⟩, delta := ⟨1, 2, by decide⟩,
      gamma := RatQ.one, C := ⟨1, 2, by decide⟩, C1 := RatQ.one } },
  { id := "GV-FI1B-06", law := "FI1b", expected := true, cert := {
      P := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
      Q := [⟨1, 10, by decide⟩, ⟨9, 10, by decide⟩],
      M := 5, kM := 2, eps := ⟨2, 5, by decide⟩, delta := ⟨1, 5, by decide⟩,
      gamma := RatQ.one, C := ⟨4, 5, by decide⟩, C1 := RatQ.one } },
  { id := "GV-FI1B-07", law := "FI1b", expected := true, cert := {
      P := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
      Q := [⟨1, 12, by decide⟩, ⟨11, 12, by decide⟩],
      M := 6, kM := 2, eps := ⟨1, 2, by decide⟩, delta := ⟨1, 2, by decide⟩,
      gamma := RatQ.one, C := ⟨1, 2, by decide⟩, C1 := RatQ.one } },
  { id := "GV-BUG1A-08", law := "BUG1a", expected := false, cert := {
      P := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
      Q := [⟨1, 4, by decide⟩, ⟨3, 4, by decide⟩],
      M := 4, kM := 2, eps := ⟨1, 4, by decide⟩, delta := ⟨1, 2, by decide⟩,
      gamma := RatQ.one, C := ⟨1, 2, by decide⟩, C1 := RatQ.one } },
  { id := "GV-BUG1B-09", law := "BUG1b", expected := false, cert := {
      P := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
      Q := [⟨1, 6, by decide⟩, ⟨5, 6, by decide⟩],
      M := 3, kM := 2, eps := RatQ.zero, delta := ⟨1, 2, by decide⟩,
      gamma := RatQ.one, C := ⟨1, 2, by decide⟩, C1 := RatQ.one } }
]

/-! ### Pillar 2 Golden Vectors (8 vectors: FI2a, FI2b, BUG2a, BUG2b) -/

structure ORBGRANDVector where
  id : String
  law : String
  expected : Bool
  cert : ORBGRANDCert

def orbgrandVectors : List ORBGRANDVector := [
  { id := "GV-FI2A-10", law := "FI2a", expected := true, cert := {
      pairs := [(1, 1), (2, 0), (3, 0), (4, 0)],
      M := 8, pComp := ⟨1, 16, by decide⟩,
      u := [⟨1, 8, by decide⟩, ⟨3, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨7, 8, by decide⟩],
      p := [⟨2, 5, by decide⟩, ⟨3, 10, by decide⟩, ⟨1, 5, by decide⟩, ⟨1, 10, by decide⟩] } },
  { id := "GV-FI2A-11", law := "FI2a", expected := true, cert := {
      pairs := [(1, 1), (2, 1), (3, 1), (4, 1)],
      M := 4, pComp := ⟨1, 4, by decide⟩,
      u := [⟨1, 8, by decide⟩, ⟨3, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨7, 8, by decide⟩],
      p := [⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩] } },
  { id := "GV-FI2A-12", law := "FI2a", expected := true, cert := {
      pairs := [(10, 0), (20, 1), (30, 0), (40, 1), (50, 0)],
      M := 16, pComp := ⟨1, 8, by decide⟩,
      u := [⟨1, 10, by decide⟩, ⟨3, 10, by decide⟩, ⟨5, 10, by decide⟩, ⟨7, 10, by decide⟩, ⟨9, 10, by decide⟩],
      p := [⟨4, 9, by decide⟩, ⟨1, 3, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 5, by decide⟩, ⟨1, 10, by decide⟩] } },
  { id := "GV-FI2A-13", law := "FI2a", expected := true, cert := {
      pairs := [(5, 1), (5, 0), (10, 1), (15, 0), (15, 1), (20, 0)],
      M := 32, pComp := ⟨1, 64, by decide⟩,
      u := [⟨1, 4, by decide⟩, ⟨3, 4, by decide⟩],
      p := [⟨1, 3, by decide⟩, ⟨1, 6, by decide⟩] } },
  { id := "GV-FI2B-14", law := "FI2b", expected := true, cert := {
      pairs := [(1, 0), (2, 1), (3, 1)],
      M := 2, pComp := ⟨1, 3, by decide⟩,
      u := [⟨1, 2, by decide⟩],
      p := [⟨1, 3, by decide⟩] } },
  { id := "GV-FI2B-15", law := "FI2b", expected := true, cert := {
      pairs := [(1, 1), (2, 0), (3, 1), (4, 0), (5, 1), (6, 0), (7, 1), (8, 0)],
      M := 10, pComp := ⟨1, 20, by decide⟩,
      u := [⟨1, 6, by decide⟩, ⟨1, 2, by decide⟩, ⟨5, 6, by decide⟩],
      p := [⟨9, 20, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 10, by decide⟩] } },
  { id := "GV-BUG2A-16", law := "BUG2a", expected := false, cert := {
      pairs := [(1, 2), (2, 0), (3, 0), (4, 0)],
      M := 8, pComp := ⟨1, 16, by decide⟩,
      u := [⟨1, 8, by decide⟩, ⟨3, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨7, 8, by decide⟩],
      p := [⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩] } },
  { id := "GV-BUG2B-17", law := "BUG2b", expected := false, cert := {
      pairs := [(1, 1), (2, 0), (3, 0), (4, 0)],
      M := 8, pComp := ⟨1, 16, by decide⟩,
      u := [⟨1, 8, by decide⟩, ⟨3, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨7, 8, by decide⟩],
      p := [⟨3, 5, by decide⟩, ⟨3, 5, by decide⟩, ⟨3, 5, by decide⟩, ⟨3, 5, by decide⟩] } }
]

/-! ### Pillar 3 Golden Vectors (8 vectors: FI3a, FI3b, BUG3a, BUG3b) -/

structure EdgeworthQVector where
  id : String
  law : String
  expected : Bool
  cert : EdgeworthQCert

def edgeworthQVectors : List EdgeworthQVector := [
  { id := "GV-FI3A-18", law := "FI3a", expected := true, cert := {
      n := 10, V := RatQ.ofNat 2, T := RatQ.ofNat 12, alpha := RatQ.one,
      z := RatQ.ofNat 3, c := ⟨1, 2, by decide⟩, phi := ⟨1, 4, by decide⟩, u := RatQ.ofInt (-2) } },
  { id := "GV-FI3A-19", law := "FI3a", expected := true, cert := {
      n := 12, V := RatQ.one, T := RatQ.ofInt (-6), alpha := RatQ.ofInt (-2),
      z := RatQ.ofNat 2, c := ⟨-1, 2, by decide⟩, phi := ⟨1, 2, by decide⟩, u := RatQ.one } },
  { id := "GV-FI3A-20", law := "FI3a", expected := true, cert := {
      n := 20, V := ⟨3, 2, by decide⟩, T := ⟨27, 4, by decide⟩, alpha := RatQ.one,
      z := RatQ.ofInt (-1), c := ⟨3, 4, by decide⟩, phi := ⟨1, 3, by decide⟩, u := RatQ.ofInt (-100) } },
  { id := "GV-FI3A-21", law := "FI3a", expected := true, cert := {
      n := 16, V := ⟨5, 4, by decide⟩, T := RatQ.zero, alpha := RatQ.zero,
      z := RatQ.zero, c := RatQ.zero, phi := ⟨2, 5, by decide⟩, u := RatQ.ofNat 3 } },
  { id := "GV-FI3B-22", law := "FI3b", expected := true, cert := {
      n := 8, V := RatQ.one, T := RatQ.ofNat 3, alpha := RatQ.one,
      z := RatQ.ofInt (-2), c := RatQ.ofNat 3, phi := ⟨1, 5, by decide⟩, u := RatQ.zero } },
  { id := "GV-FI3B-23", law := "FI3b", expected := true, cert := {
      n := 12, V := ⟨9, 25, by decide⟩, T := ⟨972, 3125, by decide⟩, alpha := ⟨4, 5, by decide⟩,
      z := RatQ.zero, c := ⟨77, 100, by decide⟩, phi := ⟨2, 5, by decide⟩, u := RatQ.one } },
  { id := "GV-BUG3A-24", law := "BUG3a", expected := false, cert := {
      n := 10, V := RatQ.ofNat 2, T := RatQ.ofNat 12, alpha := ⟨1, 2, by decide⟩,
      z := RatQ.ofNat 3, c := ⟨1, 2, by decide⟩, phi := ⟨1, 4, by decide⟩, u := RatQ.one } },
  { id := "GV-BUG3B-25", law := "BUG3b", expected := false, cert := {
      n := 12, V := ⟨9, 25, by decide⟩, T := ⟨972, 3125, by decide⟩, alpha := ⟨4, 5, by decide⟩,
      z := ⟨-5, 2, by decide⟩, c := ⟨77, 100, by decide⟩, phi := ⟨2, 5, by decide⟩, u := RatQ.one } }
]

/-! ### Pillar 4 Golden Vectors (8 vectors: FI4a, FI4b, BUG4a, BUG4b) -/

structure VURCMACVector where
  id : String
  law : String
  expected : Bool
  cert : VURCMACCert

def vurcMacVectors : List VURCMACVector := [
  { id := "GV-FI4A-26", law := "FI4a", expected := true, cert := {
      x := [RatQ.ofNat 3, RatQ.zero], y := [RatQ.ofNat 2, RatQ.zero],
      r1 := RatQ.ofNat 3, r2 := RatQ.ofNat 2, d := RatQ.one,
      outerCount := 12, innerCounts := [6, 1],
      sig := RatQ.ofNat 2, sigma2 := RatQ.one, interf := RatQ.one } },
  { id := "GV-FI4A-27", law := "FI4a", expected := true, cert := {
      x := [RatQ.ofNat 3, RatQ.ofNat 4, RatQ.zero], y := [RatQ.zero, RatQ.zero, RatQ.ofNat 3],
      r1 := RatQ.ofNat 5, r2 := RatQ.ofNat 3, d := RatQ.ofNat 2,
      outerCount := 24, innerCounts := [12, 6, 1],
      sig := RatQ.ofNat 4, sigma2 := RatQ.one, interf := RatQ.ofNat 3 } },
  { id := "GV-FI4A-28", law := "FI4a", expected := true, cert := {
      x := [⟨3, 2, by decide⟩, ⟨3, 2, by decide⟩, ⟨3, 2, by decide⟩, ⟨3, 2, by decide⟩],
      y := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
      r1 := RatQ.ofNat 3, r2 := RatQ.one, d := ⟨3, 2, by decide⟩,
      outerCount := 32, innerCounts := [16, 1],
      sig := RatQ.ofNat 3, sigma2 := ⟨1, 2, by decide⟩, interf := ⟨1, 2, by decide⟩ } },
  { id := "GV-FI4A-29", law := "FI4a", expected := true, cert := {
      x := [RatQ.zero, RatQ.ofNat 2], y := [RatQ.zero, RatQ.zero],
      r1 := RatQ.ofNat 2, r2 := RatQ.zero, d := RatQ.ofNat 2,
      outerCount := 6, innerCounts := [1],
      sig := RatQ.ofNat 5, sigma2 := RatQ.one, interf := RatQ.ofNat 2 } },
  { id := "GV-FI4B-30", law := "FI4b", expected := true, cert := {
      x := [RatQ.one, RatQ.one, RatQ.one, RatQ.one, RatQ.one, RatQ.one, RatQ.one, RatQ.ofNat 3],
      y := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩,
            RatQ.zero, RatQ.zero, RatQ.zero, RatQ.zero],
      r1 := RatQ.ofNat 4, r2 := RatQ.one, d := RatQ.ofNat 3,
      outerCount := 240, innerCounts := [64, 16, 1],
      sig := RatQ.ofNat 8, sigma2 := RatQ.one, interf := RatQ.ofNat 3 } },
  { id := "GV-FI4B-31", law := "FI4b", expected := true, cert := {
      x := [RatQ.ofNat 5, RatQ.zero], y := [RatQ.one, RatQ.zero],
      r1 := RatQ.ofNat 5, r2 := RatQ.one, d := RatQ.ofNat 4,
      outerCount := 100, innerCounts := [40, 10, 1],
      sig := RatQ.ofNat 10, sigma2 := ⟨1, 4, by decide⟩, interf := ⟨15, 4, by decide⟩ } },
  { id := "GV-BUG4A-32", law := "BUG4a", expected := false, cert := {
      x := [RatQ.ofNat 2, RatQ.zero], y := [⟨3, 2, by decide⟩, RatQ.zero],
      r1 := RatQ.ofNat 2, r2 := ⟨3, 2, by decide⟩, d := RatQ.one,
      outerCount := 12, innerCounts := [6],
      sig := RatQ.one, sigma2 := RatQ.one, interf := RatQ.one } },
  { id := "GV-BUG4B-33", law := "BUG4b", expected := false, cert := {
      x := [RatQ.ofNat 3, RatQ.zero], y := [RatQ.one, RatQ.zero],
      r1 := RatQ.ofNat 3, r2 := RatQ.one, d := RatQ.ofNat 2,
      outerCount := 12, innerCounts := [6],
      sig := RatQ.one, sigma2 := RatQ.one, interf := RatQ.zero } }
]

/-! ### Pillar 5 Golden Vectors (8 vectors: FI5a, FI5b, BUG5a, BUG5b) -/

structure TensorRMVector where
  id : String
  law : String
  expected : Bool
  cert : TensorRMCert

def tensorRmVectors : List TensorRMVector := [
  { id := "GV-FI5A-34", law := "FI5a", expected := true, cert := {
      r := 1, m := 3, h := 1, erasureCountClaim := 3,
      tensorDists := [4, 4, 4], advErrorsClaim := 7 } },
  { id := "GV-FI5A-35", law := "FI5a", expected := true, cert := {
      r := 2, m := 5, h := 2, erasureCountClaim := 7,
      tensorDists := [8, 8], advErrorsClaim := 3 } },
  { id := "GV-FI5A-36", law := "FI5a", expected := true, cert := {
      r := 1, m := 4, h := 2, erasureCountClaim := 7,
      tensorDists := [2, 4, 8], advErrorsClaim := 3 } },
  { id := "GV-FI5B-37", law := "FI5b", expected := true, cert := {
      r := 0, m := 4, h := 1, erasureCountClaim := 15,
      tensorDists := [3, 5, 7], advErrorsClaim := 7 } },
  { id := "GV-FI5B-38", law := "FI5b", expected := true, cert := {
      r := 3, m := 6, h := 2, erasureCountClaim := 7,
      tensorDists := [4, 4, 4, 4], advErrorsClaim := 31 } },
  { id := "GV-FI5B-39", law := "FI5b", expected := true, cert := {
      r := 1, m := 3, h := 0, erasureCountClaim := 0,
      tensorDists := [2, 2, 2], advErrorsClaim := 1 } },
  { id := "GV-BUG5A-40", law := "BUG5a", expected := false, cert := {
      r := 1, m := 3, h := 1, erasureCountClaim := 4,
      tensorDists := [4, 4, 4], advErrorsClaim := 7 } },
  { id := "GV-BUG5B-41", law := "BUG5b", expected := false, cert := {
      r := 1, m := 3, h := 1, erasureCountClaim := 3,
      tensorDists := [4, 4, 4], advErrorsClaim := 8 } }
]

/-! ### Compositional 5-Pillar Pipeline Golden Vectors (3 vectors) -/

structure PipelineVector where
  id : String
  law : String
  expected : Bool
  c1 : MetaVLFCert
  c2 : ORBGRANDCert
  c3 : EdgeworthQCert
  c4 : VURCMACCert
  c5 : TensorRMCert

def pipelineVectors : List PipelineVector := [
  { id := "GV-PIPE-42", law := "PIPELINE", expected := true,
    c1 := { P := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
            Q := [⟨1, 4, by decide⟩, ⟨3, 4, by decide⟩],
            M := 2, kM := 1, eps := ⟨1, 4, by decide⟩, delta := ⟨1, 2, by decide⟩,
            gamma := RatQ.one, C := ⟨1, 2, by decide⟩, C1 := RatQ.one },
    c2 := { pairs := [(1, 1), (2, 0), (3, 0), (4, 0)],
            M := 8, pComp := ⟨1, 16, by decide⟩,
            u := [⟨1, 8, by decide⟩, ⟨3, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨7, 8, by decide⟩],
            p := [⟨2, 5, by decide⟩, ⟨3, 10, by decide⟩, ⟨1, 5, by decide⟩, ⟨1, 10, by decide⟩] },
    c3 := { n := 10, V := RatQ.ofNat 2, T := RatQ.ofNat 12, alpha := RatQ.one,
            z := RatQ.ofNat 3, c := ⟨1, 2, by decide⟩, phi := ⟨1, 4, by decide⟩, u := RatQ.ofInt (-2) },
    c4 := { x := [RatQ.ofNat 3, RatQ.zero], y := [RatQ.ofNat 2, RatQ.zero],
            r1 := RatQ.ofNat 3, r2 := RatQ.ofNat 2, d := RatQ.one,
            outerCount := 12, innerCounts := [6, 1],
            sig := RatQ.ofNat 2, sigma2 := RatQ.one, interf := RatQ.one },
    c5 := { r := 1, m := 3, h := 1, erasureCountClaim := 3,
            tensorDists := [4, 4, 4], advErrorsClaim := 7 } },
  { id := "GV-PIPE-43", law := "PIPELINE", expected := true,
    c1 := { P := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
            Q := [⟨1, 6, by decide⟩, ⟨5, 6, by decide⟩],
            M := 3, kM := 1, eps := ⟨1, 3, by decide⟩, delta := ⟨1, 2, by decide⟩,
            gamma := RatQ.one, C := ⟨1, 2, by decide⟩, C1 := RatQ.one },
    c2 := { pairs := [(1, 1), (2, 1), (3, 1), (4, 1)],
            M := 4, pComp := ⟨1, 4, by decide⟩,
            u := [⟨1, 8, by decide⟩, ⟨3, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨7, 8, by decide⟩],
            p := [⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩, ⟨1, 4, by decide⟩] },
    c3 := { n := 20, V := ⟨3, 2, by decide⟩, T := ⟨27, 4, by decide⟩, alpha := RatQ.one,
            z := RatQ.ofInt (-1), c := ⟨3, 4, by decide⟩, phi := ⟨1, 3, by decide⟩, u := RatQ.ofInt (-100) },
    c4 := { x := [RatQ.ofNat 3, RatQ.ofNat 4, RatQ.zero], y := [RatQ.zero, RatQ.zero, RatQ.ofNat 3],
            r1 := RatQ.ofNat 5, r2 := RatQ.ofNat 3, d := RatQ.ofNat 2,
            outerCount := 24, innerCounts := [12, 6, 1],
            sig := RatQ.ofNat 4, sigma2 := RatQ.one, interf := RatQ.ofNat 3 },
    c5 := { r := 0, m := 4, h := 1, erasureCountClaim := 15,
            tensorDists := [3, 5, 7], advErrorsClaim := 7 } },
  { id := "GV-PIPE-44", law := "PIPELINE-FAIL", expected := false,
    c1 := { P := [⟨1, 2, by decide⟩, ⟨1, 2, by decide⟩],
            Q := [⟨1, 4, by decide⟩, ⟨3, 4, by decide⟩],
            M := 2, kM := 1, eps := ⟨1, 4, by decide⟩, delta := ⟨1, 2, by decide⟩,
            gamma := RatQ.one, C := ⟨1, 2, by decide⟩, C1 := RatQ.one },
    c2 := { pairs := [(1, 1), (2, 0), (3, 0), (4, 0)],
            M := 8, pComp := ⟨1, 16, by decide⟩,
            u := [⟨1, 8, by decide⟩, ⟨3, 8, by decide⟩, ⟨5, 8, by decide⟩, ⟨7, 8, by decide⟩],
            p := [⟨2, 5, by decide⟩, ⟨3, 10, by decide⟩, ⟨1, 5, by decide⟩, ⟨1, 10, by decide⟩] },
    c3 := { n := 12, V := ⟨9, 25, by decide⟩, T := ⟨972, 3125, by decide⟩, alpha := ⟨4, 5, by decide⟩,
            z := ⟨-5, 2, by decide⟩, c := ⟨77, 100, by decide⟩, phi := ⟨2, 5, by decide⟩, u := RatQ.one },
    c4 := { x := [RatQ.ofNat 3, RatQ.zero], y := [RatQ.ofNat 2, RatQ.zero],
            r1 := RatQ.ofNat 3, r2 := RatQ.ofNat 2, d := RatQ.one,
            outerCount := 12, innerCounts := [6, 1],
            sig := RatQ.ofNat 2, sigma2 := RatQ.one, interf := RatQ.one },
    c5 := { r := 1, m := 3, h := 1, erasureCountClaim := 3,
            tensorDists := [4, 4, 4], advErrorsClaim := 7 } }
]

def totalGoldenVectorCount : Nat :=
  metaVlfVectors.length + orbgrandVectors.length + edgeworthQVectors.length +
  vurcMacVectors.length + tensorRmVectors.length + pipelineVectors.length

theorem golden_vectors_count_eq_44 : totalGoldenVectorCount = 44 := rfl

theorem all_meta_vlf_vectors_match :
    metaVlfVectors.all (fun v => verifyMetaVLF v.cert == v.expected) = true := rfl

theorem all_orbgrand_vectors_match :
    orbgrandVectors.all (fun v => verifyORBGRAND v.cert == v.expected) = true := rfl

theorem all_edgeworth_q_vectors_match :
    edgeworthQVectors.all (fun v => verifyEdgeworthQ v.cert == v.expected) = true := rfl

theorem all_vurc_mac_vectors_match :
    vurcMacVectors.all (fun v => verifyVURCMAC v.cert == v.expected) = true := rfl

theorem all_tensor_rm_vectors_match :
    tensorRmVectors.all (fun v => verifyTensorRM v.cert == v.expected) = true := rfl

theorem all_pipeline_vectors_match :
    pipelineVectors.all (fun v => verifyFiniteInfoPipeline v.c1 v.c2 v.c3 v.c4 v.c5 == v.expected) = true := rfl

end FiniteInfoCert.GoldenVectors
