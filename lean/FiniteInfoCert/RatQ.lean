/-
  FiniteInfoCert/RatQ.lean
  Cleared-denominator exact rational & integer arithmetic, finite list algebra,
  binomial / Pascal recurrence, discrete Chebyshev sum inequality, and finite
  Cauchy-Schwarz over Q^n. Pure-Init Lean 4.37.0 (zero Mathlib, zero Classical.choice).
-/

namespace FiniteInfoCert

/-! ### Constructive Pure-Init `Int` & `Nat` Arithmetic Helpers (0 `Classical.choice`) -/

theorem int_sub_le_iff (a b c : Int) : a - b ≤ c ↔ a ≤ c + b := by
  constructor
  · intro h
    have h1 := Int.add_le_add_right h b
    rw [Int.sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := Int.add_le_add_right h (-b)
    rw [Int.add_neg_cancel_right, ← Int.sub_eq_add_neg] at h1
    exact h1

theorem int_le_sub_iff (a b c : Int) : a ≤ b - c ↔ a + c ≤ b := by
  constructor
  · intro h
    have h1 := Int.add_le_add_right h c
    rw [Int.sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := Int.add_le_add_right h (-c)
    rw [Int.add_neg_cancel_right, ← Int.sub_eq_add_neg] at h1
    exact h1

theorem int_sub_lt_iff (a b c : Int) : a - b < c ↔ a < c + b := by
  constructor
  · intro h
    have h1 := Int.add_lt_add_right h b
    rw [Int.sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := Int.add_lt_add_right h (-b)
    rw [Int.add_neg_cancel_right, ← Int.sub_eq_add_neg] at h1
    exact h1

theorem int_lt_sub_iff (a b c : Int) : a < b - c ↔ a + c < b := by
  constructor
  · intro h
    have h1 := Int.add_lt_add_right h c
    rw [Int.sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := Int.add_lt_add_right h (-c)
    rw [Int.add_neg_cancel_right, ← Int.sub_eq_add_neg] at h1
    exact h1

theorem int_toNat_pos_of_pos {z : Int} (hz : 0 < z) : 0 < z.toNat := by
  have hcast : ((z.toNat : Nat) : Int) = z := Int.toNat_of_nonneg (Int.le_of_lt hz)
  have hlt : ((0 : Nat) : Int) < ((z.toNat : Nat) : Int) := by
    rw [hcast]
    exact hz
  exact Int.ofNat_lt.mp hlt

theorem int_lt_of_le_of_ne {a b : Int} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  by_cases h : a < b
  · exact h
  · exact absurd (Int.le_antisymm hle (Int.not_lt.mp h)) hne

theorem int_ne_zero_of_pos {z : Int} (hz : 0 < z) : z ≠ 0 := by
  intro h0
  rw [h0] at hz
  exact Int.lt_irrefl 0 hz

theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := (int_le_sub_iff 0 b a).mp h
  rw [Int.zero_add] at h1
  exact h1

theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  apply (int_le_sub_iff 0 b a).mpr
  rw [Int.zero_add]
  exact h

theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  have h1 := (int_lt_sub_iff 0 b a).mp h
  rw [Int.zero_add] at h1
  exact h1

theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  apply (int_lt_sub_iff 0 b a).mpr
  rw [Int.zero_add]
  exact h

theorem int_neg_nonneg_of_nonpos {z : Int} (hz : z ≤ 0) : 0 ≤ -z := by
  have h := Int.add_le_add_right hz (-z)
  rw [Int.add_right_neg, Int.zero_add] at h
  exact h

theorem int_two_mul (z : Int) : 2 * z = z + z := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, Int.add_mul, Int.one_mul]

theorem nat_pos_of_ge_one {n : Nat} (h : n ≥ 1) : n > 0 := h
theorem nat_pos_of_ge_two {n : Nat} (h : n ≥ 2) : n > 0 := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (by decide) h)
theorem nat_sub_one_pos_of_ge_two {n : Nat} (h : n ≥ 2) : n - 1 > 0 :=
  Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) h)

/-- Exact rational `num / den` with positive denominator `den > 0`. -/
structure RatQ where
  num : Int
  den : Nat
  hden : den > 0
  deriving Repr

namespace RatQ

def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def zero : RatQ := ofNat 0
def one : RatQ := ofNat 1
def two : RatQ := ofNat 2

def mkPos (n : Int) (d : Nat) (hd : d > 0) : RatQ := ⟨n, d, hd⟩

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.hden⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def sub (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def sq (a : RatQ) : RatQ := mul a a

def pow (a : RatQ) : Nat → RatQ
  | 0 => one
  | k + 1 => mul a (pow a k)

/-- Exact rational division assuming `b.num > 0`. -/
def divPos (a b : RatQ) (hb : b.num > 0) : RatQ :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat,
    Nat.mul_pos a.hden (int_toNat_pos_of_pos hb)⟩

/-- Exact rational division assuming `b.num ≠ 0`. -/
def divNZ (a b : RatQ) (hb : b.num ≠ 0) : RatQ :=
  if h : b.num > 0 then
    divPos a b h
  else
    have hneg : -b.num > 0 := by
      have hle : b.num ≤ 0 := Int.not_lt.mp h
      have hlt : b.num < 0 := int_lt_of_le_of_ne hle hb
      have hsub := int_sub_pos_of_lt hlt
      rw [Int.zero_sub] at hsub
      exact hsub
    ⟨-(a.num * (b.den : Int)), a.den * (-b.num).toNat,
      Nat.mul_pos a.hden (int_toNat_pos_of_pos hneg)⟩

def eqv (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : RatQ) : Decidable (eqv a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : RatQ) : Decidable (le a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (a b : RatQ) : Decidable (lt a b) := inferInstanceAs (Decidable (_ < _))

def eqvB (a b : RatQ) : Bool := decide (a.num * (b.den : Int) = b.num * (a.den : Int))
def leB (a b : RatQ) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def ltB (a b : RatQ) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))

def maxZero (a : RatQ) : RatQ := if a.num ≤ 0 then zero else a
def minOne (a : RatQ) : RatQ := if a.num ≤ (a.den : Int) then a else one

/-- Canonical reduced `(num, den)` representation for JSON output & hashing. -/
def normPair (a : RatQ) : Int × Nat :=
  let g := Nat.gcd a.num.natAbs a.den
  if g = 0 then (0, 1)
  else (a.num / (g : Int), a.den / g)

def normQ (a : RatQ) : RatQ :=
  let g := Nat.gcd a.num.natAbs a.den
  if hg : g = 0 then
    a
  else
    have hgd : g ∣ a.den := Nat.gcd_dvd_right a.num.natAbs a.den
    have hpos : a.den / g > 0 := by
      have hgle : g ≤ a.den := Nat.le_of_dvd a.hden hgd
      have hgpos : g > 0 := Nat.pos_of_ne_zero hg
      exact Nat.div_pos hgle hgpos
    ⟨a.num / (g : Int), a.den / g, hpos⟩

theorem eqvB_iff (a b : RatQ) : eqvB a b = true ↔ eqv a b := ⟨of_decide_eq_true, decide_eq_true⟩

theorem leB_iff (a b : RatQ) : leB a b = true ↔ le a b := ⟨of_decide_eq_true, decide_eq_true⟩

theorem ltB_iff (a b : RatQ) : ltB a b = true ↔ lt a b := ⟨of_decide_eq_true, decide_eq_true⟩

theorem den_pos_int (a : RatQ) : (0 : Int) < (a.den : Int) :=
  Int.ofNat_lt.mpr a.hden

theorem eqv_refl (a : RatQ) : eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RatQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := int_ne_zero_of_pos (den_pos_int b)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by simp only [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by simp only [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by simp only [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_of_eqv {a b : RatQ} (h : eqv a b) : le a b := by
  unfold eqv at h; unfold le; rw [h]; exact Int.le_refl _

theorem le_of_lt {a b : RatQ} (h : lt a b) : le a b :=
  Int.le_of_lt h

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have ha : (0 : Int) < (a.den : Int) := den_pos_int a
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have hc : (0 : Int) < (c.den : Int) := den_pos_int c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h1' : a.num * (c.den : Int) * (b.den : Int) ≤ b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_right_comm a.num (c.den : Int) (b.den : Int),
        Int.mul_right_comm b.num (c.den : Int) (a.den : Int)]
    exact h1
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_right_comm c.num (a.den : Int) (b.den : Int)]
    exact Int.le_trans h1' h2
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_of_lt_of_le {a b c : RatQ} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold lt le at *
  have ha : (0 : Int) < (a.den : Int) := den_pos_int a
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have hc : (0 : Int) < (c.den : Int) := den_pos_int c
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hc
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h1' : a.num * (c.den : Int) * (b.den : Int) < b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_right_comm a.num (c.den : Int) (b.den : Int),
        Int.mul_right_comm b.num (c.den : Int) (a.den : Int)]
    exact h1
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_right_comm c.num (a.den : Int) (b.den : Int)]
    exact Int.lt_of_lt_of_le h1' h2
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem lt_of_le_of_lt {a b c : RatQ} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold lt le at *
  have ha : (0 : Int) < (a.den : Int) := den_pos_int a
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have hc : (0 : Int) < (c.den : Int) := den_pos_int c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have h1' : a.num * (c.den : Int) * (b.den : Int) ≤ b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_right_comm a.num (c.den : Int) (b.den : Int),
        Int.mul_right_comm b.num (c.den : Int) (a.den : Int)]
    exact h1
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_right_comm c.num (a.den : Int) (b.den : Int)]
    exact Int.lt_of_le_of_lt h1' h2
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem nonneg_iff (a : RatQ) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero ofNat
  simp only [Int.natCast_zero, Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem pos_iff (a : RatQ) : lt zero a ↔ 0 < a.num := by
  unfold lt zero ofNat
  simp only [Int.natCast_zero, Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem le_one_iff (a : RatQ) : le a one ↔ a.num ≤ (a.den : Int) := by
  unfold le one ofNat
  simp only [Int.natCast_one, Int.mul_one, Int.one_mul]

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  unfold le add at *
  simp only [Int.natCast_mul]
  have ha : (0 : Int) ≤ (a.den : Int) := Int.le_of_lt (den_pos_int a)
  have hb : (0 : Int) ≤ (b.den : Int) := Int.le_of_lt (den_pos_int b)
  have hc : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (den_pos_int c)
  have hd : (0 : Int) ≤ (d.den : Int) := Int.le_of_lt (den_pos_int d)
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
      ≤ b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc hd)
  have h2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int))
      ≤ d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg ha hb)
  have e1 : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int))
      = a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
        + c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    have t1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int))
        = a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      simp only [Int.mul_assoc]; simp only [Int.mul_left_comm]
    have t2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int))
        = c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [t1, t2]
  have e2 : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int))
      = b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int))
        + d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    have t1 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int))
        = b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t2 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int))
        = d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [t1, t2]
  rw [e1, e2]
  exact Int.add_le_add h1 h2

theorem add_lt_add {a b c d : RatQ} (hab : lt a b) (hcd : lt c d) :
    lt (add a c) (add b d) := by
  unfold lt add at *
  simp only [Int.natCast_mul]
  have ha : (0 : Int) < (a.den : Int) := den_pos_int a
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have hc : (0 : Int) < (c.den : Int) := den_pos_int c
  have hd : (0 : Int) < (d.den : Int) := den_pos_int d
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
      < b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hc hd)
  have h2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int))
      < d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_lt_mul_of_pos_right hcd (Int.mul_pos ha hb)
  have e1 : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int))
      = a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
        + c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    have t1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int))
        = a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      simp only [Int.mul_assoc]; simp only [Int.mul_left_comm]
    have t2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int))
        = c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [t1, t2]
  have e2 : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int))
      = b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int))
        + d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]
    have t1 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int))
        = b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t2 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int))
        = d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [t1, t2]
  rw [e1, e2]
  exact Int.add_lt_add h1 h2

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hc : le zero c) (hab : le a b) :
    le (mul c a) (mul c b) := by
  rw [nonneg_iff] at hc
  unfold le mul at *
  simp only [Int.natCast_mul]
  have hcd : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (den_pos_int c)
  have h1 : a.num * (b.den : Int) * (c.num * (c.den : Int))
      ≤ b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc hcd)
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int))
      = a.num * (b.den : Int) * (c.num * (c.den : Int)) := by
    simp only [Int.mul_assoc]; simp only [Int.mul_left_comm, Int.mul_comm]
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int))
      = b.num * (a.den : Int) * (c.num * (c.den : Int)) := by
    simp only [Int.mul_assoc]; simp only [Int.mul_left_comm, Int.mul_comm]
  rw [e1, e2]
  exact h1

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hc : le zero c) (hab : le a b) :
    le (mul a c) (mul b c) := by
  have h1 := mul_le_mul_of_nonneg_left hc hab
  unfold le mul at *
  simp only [Int.natCast_mul] at h1 ⊢
  have e1 : a.num * c.num * ((b.den : Int) * (c.den : Int))
      = c.num * a.num * ((c.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_comm]
  have e2 : b.num * c.num * ((a.den : Int) * (c.den : Int))
      = c.num * b.num * ((c.den : Int) * (a.den : Int)) := by
    simp only [Int.mul_comm]
  rw [e1, e2]
  exact h1

theorem mul_lt_mul_of_pos_left {a b c : RatQ} (hc : lt zero c) (hab : lt a b) :
    lt (mul c a) (mul c b) := by
  rw [pos_iff] at hc
  unfold lt mul at *
  simp only [Int.natCast_mul]
  have hcd : (0 : Int) < (c.den : Int) := den_pos_int c
  have h1 : a.num * (b.den : Int) * (c.num * (c.den : Int))
      < b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hc hcd)
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int))
      = a.num * (b.den : Int) * (c.num * (c.den : Int)) := by
    simp only [Int.mul_assoc]; simp only [Int.mul_left_comm, Int.mul_comm]
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int))
      = b.num * (a.den : Int) * (c.num * (c.den : Int)) := by
    simp only [Int.mul_assoc]; simp only [Int.mul_left_comm, Int.mul_comm]
  rw [e1, e2]
  exact h1

theorem mul_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [nonneg_iff] at *
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : RatQ} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  rw [pos_iff] at *
  exact Int.mul_pos ha hb

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := int_neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge h))
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem sq_nonneg (a : RatQ) : le zero (sq a) := by
  rw [nonneg_iff]
  unfold sq mul
  dsimp
  exact int_sq_nonneg a.num

theorem maxZero_nonneg (a : RatQ) : le zero (maxZero a) := by
  unfold maxZero
  split
  · exact le_refl zero
  · rename_i hnot
    rw [nonneg_iff]
    exact Int.le_of_lt (Int.lt_of_not_ge hnot)

theorem maxZero_ge_self (a : RatQ) : le a (maxZero a) := by
  unfold maxZero
  split
  · rename_i hle
    unfold le zero ofNat
    simp only [Int.natCast_one, Int.mul_one, Int.natCast_zero, Int.zero_mul]
    exact hle
  · exact le_refl a

theorem minOne_nonneg {a : RatQ} (ha : le zero a) : le zero (minOne a) := by
  unfold minOne
  split
  · exact ha
  · decide

theorem minOne_le_one (a : RatQ) : le (minOne a) one := by
  unfold minOne
  split
  · rw [le_one_iff]; assumption
  · exact le_refl one

theorem minOne_mono {a b : RatQ} (hab : le a b) : le (minOne a) (minOne b) := by
  unfold minOne
  split
  · split
    · exact hab
    · rw [le_one_iff]; assumption
  · rename_i hna
    split
    · rename_i hble
      exfalso
      have h1 : lt one a := by
        unfold lt one ofNat
        simp only [Int.natCast_one, Int.one_mul, Int.mul_one]
        exact Int.lt_of_not_ge hna
      have h2 : le b one := (le_one_iff b).mpr hble
      have h3 : lt one one := lt_of_lt_of_le (lt_of_lt_of_le h1 hab) h2
      exact Int.lt_irrefl _ h3
    · exact le_refl one

theorem sub_le_iff {a b c : RatQ} : le (sub a b) c ↔ le a (add c b) := by
  unfold le sub add
  simp only [Int.natCast_mul]
  have e1 : (a.num * (b.den : Int) - b.num * (a.den : Int)) * (c.den : Int)
      = a.num * ((c.den : Int) * (b.den : Int)) - b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.sub_mul]
    have t1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
    have t2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_right_comm]
    rw [t1, t2]
  have e2 : (c.num * (b.den : Int) + b.num * (c.den : Int)) * (a.den : Int)
      = c.num * ((a.den : Int) * (b.den : Int)) + b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.add_mul]
    have t1 : c.num * (b.den : Int) * (a.den : Int) = c.num * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]
    rw [t1]
  rw [e1, e2]
  exact int_sub_le_iff (a.num * ((c.den : Int) * (b.den : Int))) (b.num * (c.den : Int) * (a.den : Int))
    (c.num * ((a.den : Int) * (b.den : Int)))

theorem le_sub_iff {a b c : RatQ} : le a (sub b c) ↔ le (add a c) b := by
  unfold le sub add
  simp only [Int.natCast_mul]
  have e1 : (b.num * (c.den : Int) - c.num * (b.den : Int)) * (a.den : Int)
      = b.num * ((a.den : Int) * (c.den : Int)) - c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.sub_mul]
    have t1 : b.num * (c.den : Int) * (a.den : Int) = b.num * ((a.den : Int) * (c.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (a.den : Int)]
    have t2 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
      rw [Int.mul_right_comm]
    rw [t1, t2]
  have e2 : (a.num * (c.den : Int) + c.num * (a.den : Int)) * (b.den : Int)
      = a.num * ((b.den : Int) * (c.den : Int)) + c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.add_mul]
    have t1 : a.num * (c.den : Int) * (b.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int)]
    rw [t1]
  rw [e1, e2]
  exact int_le_sub_iff (a.num * ((b.den : Int) * (c.den : Int))) (b.num * ((a.den : Int) * (c.den : Int)))
    (c.num * (a.den : Int) * (b.den : Int))

theorem add_comm_eqv (a b : RatQ) : eqv (add a b) (add b a) := by
  unfold eqv add
  simp only [Int.natCast_mul]
  have h1 : a.num * (b.den : Int) + b.num * (a.den : Int)
      = b.num * (a.den : Int) + a.num * (b.den : Int) := Int.add_comm _ _
  have h2 : (b.den : Int) * (a.den : Int) = (a.den : Int) * (b.den : Int) := Int.mul_comm _ _
  rw [h1, h2]

theorem mul_add_eqv (c a b : RatQ) : eqv (mul c (add a b)) (add (mul c a) (mul c b)) := by
  unfold eqv mul add
  simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have t1 : c.num * (a.num * (b.den : Int)) * ((c.den : Int) * (a.den : Int) * ((c.den : Int) * (b.den : Int)))
      = c.num * a.num * ((c.den : Int) * (b.den : Int)) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by
    simp only [Int.mul_assoc]; simp only [Int.mul_left_comm]
  have t2 : c.num * (b.num * (a.den : Int)) * ((c.den : Int) * (a.den : Int) * ((c.den : Int) * (b.den : Int)))
      = c.num * b.num * ((c.den : Int) * (a.den : Int)) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [t1, t2]

end RatQ

/-! ### Finite List Algebra over `Int`, `Nat`, and `RatQ` (Pure Structural Recursion) -/

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def prodNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodNat xs

def maxNat : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxNat xs)

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | x :: xs, ys => match ys with
    | [] => 0
    | y :: ys => x * y + dotInt xs ys

def normSqInt (xs : List Int) : Int := dotInt xs xs

def sumRatQ : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add x (sumRatQ xs)

def dotRatQ : List RatQ → List RatQ → RatQ
  | [], _ => RatQ.zero
  | x :: xs, ys => match ys with
    | [] => RatQ.zero
    | y :: ys => RatQ.add (RatQ.mul x y) (dotRatQ xs ys)

def normSqRatQ (xs : List RatQ) : RatQ := dotRatQ xs xs

def distSqRatQ : List RatQ → List RatQ → RatQ
  | [], _ => RatQ.zero
  | x :: xs, ys => match ys with
    | [] => RatQ.zero
    | y :: ys => RatQ.add (RatQ.sq (RatQ.sub x y)) (distSqRatQ xs ys)

theorem sumRatQ_le_sumRatQ : ∀ {xs ys : List RatQ},
    xs.length = ys.length →
    (∀ i (hx : i < xs.length) (hy : i < ys.length), RatQ.le (xs[i]) (ys[i])) →
    RatQ.le (sumRatQ xs) (sumRatQ ys)
  | [], ys, hlen, _ => by
    cases ys with
    | nil => exact RatQ.le_refl RatQ.zero
    | cons _ _ => cases hlen
  | x :: xs, ys, hlen, hpw => by
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      simp only [sumRatQ]
      have hhead : RatQ.le x y := hpw 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have htail : RatQ.le (sumRatQ xs) (sumRatQ ys) :=
        sumRatQ_le_sumRatQ (Nat.succ.inj hlen) (fun i hx hy => by
          have h := hpw (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
          simp only [List.getElem_cons_succ] at h
          exact h)
      exact RatQ.add_le_add hhead htail

theorem sumRatQ_lt_sumRatQ : ∀ {xs ys : List RatQ},
    xs.length = ys.length →
    xs.length > 0 →
    (∀ i (hx : i < xs.length) (hy : i < ys.length), RatQ.lt (xs[i]) (ys[i])) →
    RatQ.lt (sumRatQ xs) (sumRatQ ys)
  | [], _, _, hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | x :: xs, ys, hlen, _, hpw => by
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hhead : RatQ.lt x y := hpw 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp only [sumRatQ, RatQ.add, RatQ.zero, RatQ.ofNat, RatQ.lt] at hhead ⊢
          simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.natCast_zero, Int.zero_mul, Int.add_zero]
          exact hhead
        | cons _ _ => cases hlen
      | cons x2 xs' =>
        cases ys with
        | nil => cases hlen
        | cons y2 ys' =>
          simp only [sumRatQ]
          have hhead : RatQ.lt x y := hpw 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have htail : RatQ.lt (sumRatQ (x2 :: xs')) (sumRatQ (y2 :: ys')) :=
            sumRatQ_lt_sumRatQ (Nat.succ.inj hlen) (Nat.zero_lt_succ _) (fun i hx hy => by
              have h := hpw (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
              simp only [List.getElem_cons_succ] at h
              exact h)
          exact RatQ.add_lt_add hhead htail

theorem sumRatQ_nonneg : ∀ {xs : List RatQ},
    (∀ x ∈ xs, RatQ.le RatQ.zero x) → RatQ.le RatQ.zero (sumRatQ xs)
  | [], _ => RatQ.le_refl RatQ.zero
  | x :: xs, h => by
    simp only [sumRatQ]
    have hx : RatQ.le RatQ.zero x := h x (List.Mem.head _)
    have hxs : RatQ.le RatQ.zero (sumRatQ xs) := sumRatQ_nonneg (fun y hy => h y (List.Mem.tail _ hy))
    have hadd := RatQ.add_le_add hx hxs
    have hz : RatQ.eqv RatQ.zero (RatQ.add RatQ.zero RatQ.zero) := by decide
    exact RatQ.le_trans (RatQ.le_of_eqv hz) hadd

theorem sumRatQ_mul_const_left (c : RatQ) : ∀ (xs : List RatQ),
    RatQ.eqv (RatQ.mul c (sumRatQ xs)) (sumRatQ (xs.map (RatQ.mul c)))
  | [] => by
    simp only [List.map, sumRatQ, RatQ.eqv, RatQ.mul, RatQ.zero, RatQ.ofNat,
      Int.natCast_zero, Int.mul_zero, Int.zero_mul]
  | x :: xs => by
    simp only [List.map, sumRatQ]
    have h1 := RatQ.mul_add_eqv c x (sumRatQ xs)
    have ih := sumRatQ_mul_const_left c xs
    have h2 : RatQ.eqv (RatQ.add (RatQ.mul c x) (RatQ.mul c (sumRatQ xs)))
        (RatQ.add (RatQ.mul c x) (sumRatQ (xs.map (RatQ.mul c)))) := by
      unfold RatQ.eqv at ih
      unfold RatQ.eqv RatQ.add
      simp only [Int.natCast_mul]
      rw [Int.add_mul, Int.add_mul]
      have t1 : (RatQ.mul c x).num * (RatQ.mul c (sumRatQ xs)).den *
          ((RatQ.mul c x).den * (sumRatQ (xs.map (RatQ.mul c))).den)
          = (RatQ.mul c x).num * (sumRatQ (xs.map (RatQ.mul c))).den *
          ((RatQ.mul c x).den * (RatQ.mul c (sumRatQ xs)).den) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have t2 : (RatQ.mul c (sumRatQ xs)).num * (RatQ.mul c x).den *
          ((RatQ.mul c x).den * (sumRatQ (xs.map (RatQ.mul c))).den)
          = (sumRatQ (xs.map (RatQ.mul c))).num * (RatQ.mul c x).den *
          ((RatQ.mul c x).den * (RatQ.mul c (sumRatQ xs)).den) := by
        have eqL : (RatQ.mul c (sumRatQ xs)).num * (RatQ.mul c x).den *
            ((RatQ.mul c x).den * (sumRatQ (xs.map (RatQ.mul c))).den)
            = ((RatQ.mul c (sumRatQ xs)).num * (sumRatQ (xs.map (RatQ.mul c))).den) *
              ((RatQ.mul c x).den * (RatQ.mul c x).den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have eqR : (sumRatQ (xs.map (RatQ.mul c))).num * (RatQ.mul c x).den *
            ((RatQ.mul c x).den * (RatQ.mul c (sumRatQ xs)).den)
            = ((sumRatQ (xs.map (RatQ.mul c))).num * (RatQ.mul c (sumRatQ xs)).den) *
              ((RatQ.mul c x).den * (RatQ.mul c x).den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [eqL, eqR, ih]
      rw [t1, t2]
    exact RatQ.eqv_trans h1 h2

/-! ### Exact Finite Cauchy-Schwarz over `List Int` and `List RatQ` -/

private def sumSqDetInt (a b : Int) : List Int → List Int → Int
  | [], _ => 0
  | x :: xs, ys => match ys with
    | [] => 0
    | y :: ys => (a * y - b * x) * (a * y - b * x) + sumSqDetInt a b xs ys

private theorem sumSqDetInt_nonneg (a b : Int) : ∀ (xs ys : List Int), 0 ≤ sumSqDetInt a b xs ys
  | [], _ => Int.le_refl 0
  | x :: xs, ys => by
    cases ys with
    | nil => exact Int.le_refl 0
    | cons y ys =>
      unfold sumSqDetInt
      exact Int.add_nonneg (RatQ.int_sq_nonneg _) (sumSqDetInt_nonneg a b xs ys)

private theorem sumSqDetInt_expand (a b : Int) : ∀ (xs ys : List Int),
    xs.length = ys.length →
    sumSqDetInt a b xs ys = a * a * normSqInt ys - 2 * (a * b) * dotInt xs ys + b * b * normSqInt xs
  | [], ys, hlen => by
    cases ys with
    | nil =>
      simp only [sumSqDetInt, normSqInt, dotInt, Int.mul_zero, Int.sub_zero, Int.add_zero]
    | cons _ _ => cases hlen
  | x :: xs, ys, hlen => by
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      have ih := sumSqDetInt_expand a b xs ys (Nat.succ.inj hlen)
      simp only [sumSqDetInt, normSqInt, dotInt] at ih ⊢
      have hstep : (a * y - b * x) * (a * y - b * x) = a * a * (y * y) - 2 * (a * b) * (x * y) + b * b * (x * x) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have t1 : a * y * (a * y) = a * a * (y * y) := by simp only [Int.mul_comm, Int.mul_left_comm]
        have t2 : a * y * (b * x) = a * b * (x * y) := by simp only [Int.mul_comm, Int.mul_left_comm]
        have t3 : b * x * (a * y) = a * b * (x * y) := by simp only [Int.mul_comm, Int.mul_left_comm]
        have t4 : b * x * (b * x) = b * b * (x * x) := by simp only [Int.mul_comm, Int.mul_left_comm]
        have t5 : 2 * (a * b) * (x * y) = a * b * (x * y) + a * b * (x * y) := by
          rw [Int.mul_assoc, int_two_mul]
        rw [t1, t2, t3, t4, t5]
        simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm, Int.add_left_comm]
      rw [ih, hstep, Int.mul_add, Int.mul_add, Int.mul_add]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm]

/-- Finite Cauchy-Schwarz inequality over `Int^n` (arbitrary length `n`, pure constructive). -/
theorem cauchy_schwarz_int : ∀ (xs ys : List Int),
    xs.length = ys.length →
    dotInt xs ys * dotInt xs ys ≤ normSqInt xs * normSqInt ys
  | [], ys, hlen => by
    cases ys with
    | nil => exact Int.le_refl 0
    | cons _ _ => cases hlen
  | a :: xs, ys, hlen => by
    cases ys with
    | nil => cases hlen
    | cons b ys =>
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      have ih := cauchy_schwarz_int xs ys hlen'
      have hdet := sumSqDetInt_nonneg a b xs ys
      have hexp := sumSqDetInt_expand a b xs ys hlen'
      rw [hexp] at hdet
      simp only [dotInt, normSqInt] at ih hdet ⊢
      have lhs_eq : (a * b + dotInt xs ys) * (a * b + dotInt xs ys)
          = a * a * (b * b) + 2 * (a * b) * dotInt xs ys + dotInt xs ys * dotInt xs ys := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have t1 : a * b * (a * b) = a * a * (b * b) := by simp only [Int.mul_comm, Int.mul_left_comm]
        have t2 : dotInt xs ys * (a * b) = a * b * dotInt xs ys := Int.mul_comm _ _
        have t3 : 2 * (a * b) * dotInt xs ys = a * b * dotInt xs ys + a * b * dotInt xs ys := by
          rw [Int.mul_assoc, int_two_mul]
        rw [t1, t2, t3]
        simp only [Int.add_assoc]
      have rhs_eq : (a * a + dotInt xs xs) * (b * b + dotInt ys ys)
          = a * a * (b * b) + a * a * dotInt ys ys + b * b * dotInt xs xs + dotInt xs xs * dotInt ys ys := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have t1 : dotInt xs xs * (b * b) = b * b * dotInt xs xs := Int.mul_comm _ _
        rw [t1]
        simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
      rw [lhs_eq, rhs_eq]
      have hstep1 : 2 * (a * b) * dotInt xs ys ≤ a * a * dotInt ys ys + b * b * dotInt xs xs := by
        have hre : a * a * dotInt ys ys - 2 * (a * b) * dotInt xs ys + b * b * dotInt xs xs
            = (a * a * dotInt ys ys + b * b * dotInt xs xs) - 2 * (a * b) * dotInt xs ys := by
          simp only [Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
        rw [hre] at hdet
        exact int_le_of_sub_nonneg hdet
      have hcomb := Int.add_le_add (Int.add_le_add (Int.le_refl (a * a * (b * b))) hstep1) ih
      simp only [Int.add_assoc] at hcomb ⊢
      exact hcomb

/-- Exact finite Cauchy-Schwarz over `RatQ^n` via common-denominator lifting. -/
def listCommonDen : List RatQ → Nat
  | [] => 1
  | x :: xs => x.den * listCommonDen xs

theorem listCommonDen_pos : ∀ (xs : List RatQ), listCommonDen xs > 0
  | [] => Nat.zero_lt_one
  | x :: xs => Nat.mul_pos x.hden (listCommonDen_pos xs)

def scaleRatQList (D : Nat) (xs : List RatQ) : List Int :=
  xs.map (fun x => x.num * Int.ofNat (D / x.den))

theorem scaleRatQList_length (D : Nat) (xs : List RatQ) :
    (scaleRatQList D xs).length = xs.length :=
  List.length_map _

private theorem dvd_listCommonDen : ∀ {xs : List RatQ} {x : RatQ}, x ∈ xs → x.den ∣ listCommonDen xs
  | [], _, h => by cases h
  | a :: xs, x, h => by
    simp only [listCommonDen]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.dvd_mul_right x.den (listCommonDen xs)
    · exact Nat.dvd_trans (dvd_listCommonDen hmem) (Nat.dvd_mul_left (listCommonDen xs) a.den)

private theorem scale_dot_eqv (Dx Dy : Nat) (hDx : Dx > 0) (hDy : Dy > 0) :
    ∀ (xs ys : List RatQ),
      xs.length = ys.length →
      (∀ x ∈ xs, x.den ∣ Dx) →
      (∀ y ∈ ys, y.den ∣ Dy) →
      RatQ.eqv (dotRatQ xs ys) ⟨dotInt (scaleRatQList Dx xs) (scaleRatQList Dy ys), Dx * Dy, Nat.mul_pos hDx hDy⟩
  | [], ys, hlen, _, _ => by
    cases ys with
    | nil =>
      simp only [List.map, dotRatQ, scaleRatQList, dotInt, RatQ.eqv, RatQ.zero, RatQ.ofNat,
        Int.natCast_zero, Int.zero_mul]
    | cons _ _ => cases hlen
  | x :: xs, ys, hlen, hxs, hys => by
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      have hx_dvd : x.den ∣ Dx := hxs x (List.Mem.head _)
      have hy_dvd : y.den ∣ Dy := hys y (List.Mem.head _)
      have ih := scale_dot_eqv Dx Dy hDx hDy xs ys (Nat.succ.inj hlen)
        (fun a ha => hxs a (List.Mem.tail _ ha)) (fun b hb => hys b (List.Mem.tail _ hb))
      simp only [dotRatQ, scaleRatQList, List.map, dotInt] at ih ⊢
      unfold RatQ.eqv at ih
      unfold RatQ.eqv RatQ.add RatQ.mul
      simp only [Int.natCast_mul] at ih ⊢
      have hx_mul : (x.den : Int) * Int.ofNat (Dx / x.den) = (Dx : Int) := by
        have hnat : x.den * (Dx / x.den) = Dx := Nat.mul_div_cancel' hx_dvd
        change ((x.den : Int) * ((Dx / x.den : Nat) : Int) = (Dx : Int))
        rw [← Int.natCast_mul, hnat]
      have hy_mul : (y.den : Int) * Int.ofNat (Dy / y.den) = (Dy : Int) := by
        have hnat : y.den * (Dy / y.den) = Dy := Nat.mul_div_cancel' hy_dvd
        change ((y.den : Int) * ((Dy / y.den : Nat) : Int) = (Dy : Int))
        rw [← Int.natCast_mul, hnat]
      rw [Int.add_mul, Int.add_mul]
      have t1 : x.num * y.num * ((dotRatQ xs ys).den : Int) * ((Dx : Int) * (Dy : Int))
          = x.num * Int.ofNat (Dx / x.den) * (y.num * Int.ofNat (Dy / y.den)) *
            ((x.den : Int) * (y.den : Int) * ((dotRatQ xs ys).den : Int)) := by
        calc
          x.num * y.num * ((dotRatQ xs ys).den : Int) * ((Dx : Int) * (Dy : Int))
              = x.num * y.num * ((dotRatQ xs ys).den : Int) *
                (((x.den : Int) * Int.ofNat (Dx / x.den)) * ((y.den : Int) * Int.ofNat (Dy / y.den))) := by
                  rw [hx_mul, hy_mul]
          _ = x.num * Int.ofNat (Dx / x.den) * (y.num * Int.ofNat (Dy / y.den)) *
                ((x.den : Int) * (y.den : Int) * ((dotRatQ xs ys).den : Int)) := by
                  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have t2 : (dotRatQ xs ys).num * ((x.den : Int) * (y.den : Int)) * ((Dx : Int) * (Dy : Int))
          = dotInt (xs.map (fun x => x.num * Int.ofNat (Dx / x.den)))
              (ys.map (fun x => x.num * Int.ofNat (Dy / x.den))) *
            ((x.den : Int) * (y.den : Int) * ((dotRatQ xs ys).den : Int)) := by
        calc
          (dotRatQ xs ys).num * ((x.den : Int) * (y.den : Int)) * ((Dx : Int) * (Dy : Int))
              = ((dotRatQ xs ys).num * ((Dx : Int) * (Dy : Int))) * ((x.den : Int) * (y.den : Int)) := by
                  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = (dotInt (xs.map (fun x => x.num * Int.ofNat (Dx / x.den)))
                (ys.map (fun x => x.num * Int.ofNat (Dy / x.den))) * ((dotRatQ xs ys).den : Int)) *
                ((x.den : Int) * (y.den : Int)) := by rw [ih]
          _ = dotInt (xs.map (fun x => x.num * Int.ofNat (Dx / x.den)))
                (ys.map (fun x => x.num * Int.ofNat (Dy / x.den))) *
              ((x.den : Int) * (y.den : Int) * ((dotRatQ xs ys).den : Int)) := by
                  simp only [Int.mul_assoc, Int.mul_comm]
      rw [t1, t2]

/-- Finite Cauchy-Schwarz inequality over arbitrary-length `RatQ` vectors. -/
theorem cauchy_schwarz_ratQ (xs ys : List RatQ) (hlen : xs.length = ys.length) :
    RatQ.le (RatQ.sq (dotRatQ xs ys)) (RatQ.mul (normSqRatQ xs) (normSqRatQ ys)) := by
  let Dx := listCommonDen xs
  let Dy := listCommonDen ys
  have hDx : Dx > 0 := listCommonDen_pos xs
  have hDy : Dy > 0 := listCommonDen_pos ys
  have hdot := scale_dot_eqv Dx Dy hDx hDy xs ys hlen
    (fun x hx => dvd_listCommonDen hx) (fun y hy => dvd_listCommonDen hy)
  have hnx := scale_dot_eqv Dx Dx hDx hDx xs xs rfl
    (fun x hx => dvd_listCommonDen hx) (fun x hx => dvd_listCommonDen hx)
  have hny := scale_dot_eqv Dy Dy hDy hDy ys ys rfl
    (fun y hy => dvd_listCommonDen hy) (fun y hy => dvd_listCommonDen hy)
  have hcs := cauchy_schwarz_int (scaleRatQList Dx xs) (scaleRatQList Dy ys)
    (by rw [scaleRatQList_length, scaleRatQList_length, hlen])
  have hL : RatQ.eqv (RatQ.sq (dotRatQ xs ys))
      ⟨dotInt (scaleRatQList Dx xs) (scaleRatQList Dy ys) * dotInt (scaleRatQList Dx xs) (scaleRatQList Dy ys),
        (Dx * Dy) * (Dx * Dy), Nat.mul_pos (Nat.mul_pos hDx hDy) (Nat.mul_pos hDx hDy)⟩ := by
    unfold RatQ.eqv at hdot
    unfold RatQ.eqv RatQ.sq RatQ.mul
    simp only [Int.natCast_mul] at hdot ⊢
    calc
      (dotRatQ xs ys).num * (dotRatQ xs ys).num * (((Dx : Int) * (Dy : Int)) * ((Dx : Int) * (Dy : Int)))
          = ((dotRatQ xs ys).num * ((Dx : Int) * (Dy : Int))) * ((dotRatQ xs ys).num * ((Dx : Int) * (Dy : Int))) := by
              simp only [Int.mul_assoc]; simp only [Int.mul_left_comm]
      _ = (dotInt (scaleRatQList Dx xs) (scaleRatQList Dy ys) * ((dotRatQ xs ys).den : Int)) *
          (dotInt (scaleRatQList Dx xs) (scaleRatQList Dy ys) * ((dotRatQ xs ys).den : Int)) := by
              rw [hdot]
      _ = dotInt (scaleRatQList Dx xs) (scaleRatQList Dy ys) * dotInt (scaleRatQList Dx xs) (scaleRatQList Dy ys) *
          (((dotRatQ xs ys).den : Int) * ((dotRatQ xs ys).den : Int)) := by
              simp only [Int.mul_assoc]; simp only [Int.mul_left_comm]
  have hR : RatQ.eqv
      ⟨normSqInt (scaleRatQList Dx xs) * normSqInt (scaleRatQList Dy ys),
        (Dx * Dy) * (Dx * Dy), Nat.mul_pos (Nat.mul_pos hDx hDy) (Nat.mul_pos hDx hDy)⟩
      (RatQ.mul (normSqRatQ xs) (normSqRatQ ys)) := by
    unfold RatQ.eqv at hnx hny
    unfold RatQ.eqv normSqRatQ RatQ.mul normSqInt
    simp only [Int.natCast_mul] at hnx hny ⊢
    calc
      dotInt (scaleRatQList Dx xs) (scaleRatQList Dx xs) * dotInt (scaleRatQList Dy ys) (scaleRatQList Dy ys) *
          (((dotRatQ xs xs).den : Int) * ((dotRatQ ys ys).den : Int))
          = (dotInt (scaleRatQList Dx xs) (scaleRatQList Dx xs) * ((dotRatQ xs xs).den : Int)) *
            (dotInt (scaleRatQList Dy ys) (scaleRatQList Dy ys) * ((dotRatQ ys ys).den : Int)) := by
              simp only [Int.mul_assoc]; simp only [Int.mul_left_comm]
      _ = ((dotRatQ xs xs).num * ((Dx : Int) * (Dx : Int))) *
          ((dotRatQ ys ys).num * ((Dy : Int) * (Dy : Int))) := by rw [← hnx, ← hny]
      _ = (dotRatQ xs xs).num * (dotRatQ ys ys).num * (((Dx : Int) * (Dy : Int)) * ((Dx : Int) * (Dy : Int))) := by
              simp only [Int.mul_assoc]; simp only [Int.mul_left_comm]
  have hmid : RatQ.le
      ⟨dotInt (scaleRatQList Dx xs) (scaleRatQList Dy ys) * dotInt (scaleRatQList Dx xs) (scaleRatQList Dy ys),
        (Dx * Dy) * (Dx * Dy), Nat.mul_pos (Nat.mul_pos hDx hDy) (Nat.mul_pos hDx hDy)⟩
      ⟨normSqInt (scaleRatQList Dx xs) * normSqInt (scaleRatQList Dy ys),
        (Dx * Dy) * (Dx * Dy), Nat.mul_pos (Nat.mul_pos hDx hDy) (Nat.mul_pos hDx hDy)⟩ := by
    unfold RatQ.le
    exact Int.mul_le_mul_of_nonneg_right hcs (Int.natCast_nonneg _)
  exact RatQ.le_trans (RatQ.le_of_eqv hL) (RatQ.le_trans hmid (RatQ.le_of_eqv hR))

/-! ### Discrete Chebyshev Sum Inequality (Opposite Monotonicity, Arbitrary Length) -/

def NondecreasingInt : List Int → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≤ y) ∧ NondecreasingInt xs

def NonincreasingInt : List Int → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, y ≤ x) ∧ NonincreasingInt xs

private def chebTerm (a b : Int) : List Int → List Int → Int
  | [], _ => 0
  | x :: xs, ys => match ys with
    | [] => 0
    | y :: ys => (a - x) * (y - b) + chebTerm a b xs ys

private theorem chebTerm_nonneg (a b : Int) : ∀ (xs ys : List Int),
    xs.length = ys.length →
    (∀ x ∈ xs, a ≤ x) →
    (∀ y ∈ ys, y ≤ b) →
    0 ≤ chebTerm a b xs ys
  | [], ys, hlen, _, _ => by
    cases ys with
    | nil => exact Int.le_refl 0
    | cons _ _ => cases hlen
  | x :: xs, ys, hlen, hax, hyb => by
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      unfold chebTerm
      have hx : a ≤ x := hax x (List.Mem.head _)
      have hy : y ≤ b := hyb y (List.Mem.head _)
      have hprod : 0 ≤ (a - x) * (y - b) := by
        have h1 : 0 ≤ (x - a) * (b - y) :=
          Int.mul_nonneg (int_sub_nonneg_of_le hx) (int_sub_nonneg_of_le hy)
        have h2 : (a - x) * (y - b) = (x - a) * (b - y) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have c1 : x * b = b * x := Int.mul_comm _ _
          have c2 : a * b = b * a := Int.mul_comm _ _
          have c3 : x * y = y * x := Int.mul_comm _ _
          have c4 : a * y = y * a := Int.mul_comm _ _
          simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
        rw [h2]
        exact h1
      have hrest := chebTerm_nonneg a b xs ys (Nat.succ.inj hlen)
        (fun u hu => hax u (List.Mem.tail _ hu)) (fun v hv => hyb v (List.Mem.tail _ hv))
      exact Int.add_nonneg hprod hrest

private theorem chebTerm_expand (a b : Int) : ∀ (xs ys : List Int),
    xs.length = ys.length →
    chebTerm a b xs ys = a * sumInt ys + b * sumInt xs - (xs.length : Int) * (a * b) - dotInt xs ys
  | [], ys, hlen => by
    cases ys with
    | nil =>
      simp only [chebTerm, sumInt, dotInt, List.length_nil, Int.natCast_zero,
        Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero]
    | cons _ _ => cases hlen
  | x :: xs, ys, hlen => by
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      have ih := chebTerm_expand a b xs ys (Nat.succ.inj hlen)
      simp only [chebTerm, sumInt, dotInt, List.length_cons, Int.natCast_add, Int.natCast_one] at ih ⊢
      have hstep : (a - x) * (y - b) = a * y + b * x - a * b - x * y := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have : x * b = b * x := Int.mul_comm x b
        rw [this]
        simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      rw [ih, hstep, Int.mul_add, Int.mul_add, Int.add_mul, Int.one_mul]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm]

/-- Discrete Chebyshev sum inequality: for nondecreasing `u` and nonincreasing `p` of equal length `m`,
    `m * (∑ u_k p_k) ≤ (∑ u_k) * (∑ p_k)`. -/
theorem chebyshev_sum_opp_mono_int : ∀ (u p : List Int),
    u.length = p.length →
    NondecreasingInt u →
    NonincreasingInt p →
    (u.length : Int) * dotInt u p ≤ sumInt u * sumInt p
  | [], p, hlen, _, _ => by
    cases p with
    | nil => exact Int.le_refl 0
    | cons _ _ => cases hlen
  | a :: xs, p, hlen, hu, hp => by
    cases p with
    | nil => cases hlen
    | cons b ys =>
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      have ih := chebyshev_sum_opp_mono_int xs ys hlen' hu.2 hp.2
      have hct := chebTerm_nonneg a b xs ys hlen' hu.1 hp.1
      have hexp := chebTerm_expand a b xs ys hlen'
      rw [hexp] at hct
      simp only [dotInt, sumInt, List.length_cons, Int.natCast_add, Int.natCast_one] at ih hct ⊢
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
      have hcomm : sumInt xs * b = b * sumInt xs := Int.mul_comm _ _
      rw [hcomm]
      have hstep : (xs.length : Int) * (a * b) + dotInt xs ys ≤ a * sumInt ys + b * sumInt xs := by
        have hre : a * sumInt ys + b * sumInt xs - (xs.length : Int) * (a * b) - dotInt xs ys
            = (a * sumInt ys + b * sumInt xs) - ((xs.length : Int) * (a * b) + dotInt xs ys) := by
          simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
        rw [hre] at hct
        exact int_le_of_sub_nonneg hct
      have hsum := Int.add_le_add (Int.add_le_add (Int.le_refl (a * b)) hstep) ih
      have eL : (xs.length : Int) * (a * b) + (xs.length : Int) * dotInt xs ys + (a * b + dotInt xs ys)
          = a * b + ((xs.length : Int) * (a * b) + dotInt xs ys) + (xs.length : Int) * dotInt xs ys := by
        simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
      have eR : a * b + b * sumInt xs + (a * sumInt ys + sumInt xs * sumInt ys)
          = a * b + (a * sumInt ys + b * sumInt xs) + sumInt xs * sumInt ys := by
        simp only [Int.add_assoc, Int.add_left_comm]
      rw [eL, eR]
      exact hsum

/-! ### Exact Binomial Coefficients & Pascal / Plotkin Recurrence -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n (k + 1) + binom n k

def binomSum (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | r + 1 => binomSum n r + binom n (r + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n (k + 1) + binom n k := rfl

theorem binom_eq_zero_of_lt : ∀ (n k : Nat), n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    simp only [binom]
    have hlt : n < k := Nat.lt_of_succ_lt_succ h
    have hlt1 : n < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
    rw [binom_eq_zero_of_lt n (k + 1) hlt1, binom_eq_zero_of_lt n k hlt]

theorem binom_self : ∀ (n : Nat), binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binom]
    rw [binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n), binom_self n]

theorem binomSum_mono_r (n : Nat) : ∀ {r1 r2 : Nat}, r1 ≤ r2 → binomSum n r1 ≤ binomSum n r2
  | r1, r2, h => by
    induction r2 with
    | zero =>
      have : r1 = 0 := Nat.le_zero.mp h
      subst this; exact Nat.le_refl _
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact Nat.le_refl _
      · have hle : r1 ≤ k := Nat.le_of_lt_succ hlt
        exact Nat.le_trans (ih hle) (Nat.le_add_right _ _)

/-- Exact Plotkin dimension recurrence: `∑_{k=0}^{r+1} C(m+1,k) = ∑_{k=0}^{r+1} C(m,k) + ∑_{k=0}^r C(m,k)`. -/
theorem binomSum_pascal_recurrence (m : Nat) : ∀ (r : Nat),
    binomSum (m + 1) (r + 1) = binomSum m (r + 1) + binomSum m r
  | 0 => by
    simp only [binomSum, binom, binom_zero_right]
    simp only [Nat.add_comm]
  | r + 1 => by
    simp only [binomSum]
    have ih := binomSum_pascal_recurrence m r
    simp only [binomSum] at ih
    rw [ih, binom_succ_succ m (r + 1)]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem binomSum_succ_le_double (m r : Nat) : binomSum (m + 1) r ≤ 2 * binomSum m r := by
  cases r with
  | zero =>
    simp only [binomSum, binom_zero_right]
    decide
  | succ k =>
    rw [binomSum_pascal_recurrence m k]
    have hmono : binomSum m k ≤ binomSum m (k + 1) := binomSum_mono_r m (Nat.le_succ k)
    have h2 : 2 * binomSum m (k + 1) = binomSum m (k + 1) + binomSum m (k + 1) := by
      rw [Nat.two_mul]
    rw [h2]
    exact Nat.add_le_add_left hmono _

theorem binomSum_ge_one (n r : Nat) : binomSum n r ≥ 1 := by
  induction r with
  | zero =>
    simp only [binomSum, binom_zero_right]
    exact Nat.le_refl 1
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem binomSum_full_eq_pow_two : ∀ (n : Nat), binomSum n n = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [binomSum_pascal_recurrence n n]
    have htop : binomSum n (n + 1) = binomSum n n := by
      simp only [binomSum]
      rw [binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]
    rw [htop, binomSum_full_eq_pow_two n, Nat.pow_succ, Nat.mul_two]

theorem binomSum_le_pow_two (n r : Nat) : binomSum n r ≤ 2 ^ n := by
  induction n generalizing r with
  | zero =>
    induction r with
    | zero => exact Nat.le_refl 1
    | succ k ih =>
      simp only [binomSum, binom, Nat.add_zero]
      exact ih
  | succ m ih =>
    have h1 := binomSum_succ_le_double m r
    have h2 := ih r
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 2 h2)

end FiniteInfoCert
