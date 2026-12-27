/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Diffusion width interface: sigma squared is the intercept, slope exact

Known relation, stated plainly: mean-squared
displacement grows linearly in time, here carried
with a declared sharp coefficient `a` absorbing the
known constants and dimension factor, declared, not
assigned. The Brownian-motion record (Einstein 1905,
Annalen der Physik 322, 549-560, DOI
10.1002/andp.19053220806) is cited qualitatively
only; no measured value is used anywhere.
Candidate: the sector density is read through an
interface of width sigma, so the displacement readout
carries a constant intercept sigma squared above the
sharp line at every time, the fractional excess
falls as time grows, two readouts recover slope and
intercept exactly while a single readout cannot split
coefficient, width, and time, and the discrete walk
accumulates with exact closed forms. Distinct from
InterfaceWidthEvolution (scalar filter width),
GravityHesitanceAtmosphere (scale height), and
LocalClockInterface (clock rate): here the readout
is displacement squared, the width enters as an
intercept rather than a softening ratio, and slope
identification is the discriminator.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known diffusion
relation and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.DiffusionWidthInterface

public section

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h' h'
    grind

theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
  grind

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

theorem exists_nat_gt (x : Rat) : ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat)) ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat))
        = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int)) = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]
    grind

/-! ## Absolute value and powers -/

/-- Absolute value on `Rat`, by cases on sign. -/
@[expose] def absR (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

theorem absR_of_nonneg {a : Rat} (h : 0 ≤ a) :
    absR a = a := by
  simp [absR, h]

theorem absR_of_nonpos {a : Rat} (h : a ≤ 0) :
    absR a = -a := by
  by_cases h1 : 0 ≤ a
  · have : a = 0 := by grind
    rw [this]
    simp [absR]
  · simp [absR, h1]

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; exact h
  · rw [absR_of_nonpos (by grind)]; grind

theorem le_absR (a : Rat) : a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem neg_le_absR (a : Rat) : -a ≤ absR a := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem absR_pos_of_ne {a : Rat} (h : a ≠ 0) :
    0 < absR a := by
  have h1 := absR_nonneg a
  by_cases h2 : absR a = 0
  · by_cases h3 : 0 ≤ a
    · rw [absR_of_nonneg h3] at h2; exact absurd h2 h
    · rw [absR_of_nonpos (by grind)] at h2
      exact absurd (by grind : a = 0) h
  · grind

theorem absR_eq_zero {a : Rat} : absR a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases h1 : 0 ≤ a
    · rw [absR_of_nonneg h1] at h; exact h
    · rw [absR_of_nonpos (by grind)] at h; grind
  · intro h; rw [h]; simp [absR]

theorem absR_neg (x : Rat) : absR (-x) = absR x := by
  by_cases h : 0 ≤ x
  · rw [absR_of_nonpos (by grind), absR_of_nonneg h]
    grind
  · rw [absR_of_nonneg (by grind),
      absR_of_nonpos (by grind)]

theorem absR_mul (a b : Rat) :
    absR (a * b) = absR a * absR b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [absR_of_nonneg (Rat.mul_nonneg ha hb),
      absR_of_nonneg ha, absR_of_nonneg hb]
  · rw [absR_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ha (by grind)),
      absR_of_nonneg ha, absR_of_nonpos (by grind : b ≤ 0)]
    grind
  · have hle : a * b ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos hb
        (show a ≤ 0 by grind)
      grind
    rw [absR_of_nonpos hle, absR_of_nonpos (by grind : a ≤ 0),
      absR_of_nonneg hb]
    grind
  · have h : (0 : Rat) ≤ a * b := by
      have h1 := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind)
        (show (0 : Rat) ≤ -b by grind)
      grind
    rw [absR_of_nonneg h, absR_of_nonpos (by grind : a ≤ 0),
      absR_of_nonpos (by grind : b ≤ 0)]
    grind

/-- Rational power by recursion on the exponent. -/
@[expose] def powR (a : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => a * powR a n

theorem powR_zero (a : Rat) : powR a 0 = 1 := rfl

theorem powR_succ (a : Rat) (n : Nat) :
    powR a (n + 1) = a * powR a n := rfl

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) :
    0 ≤ powR a n := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ]; exact Rat.mul_nonneg ha ih

theorem powR_pos {a : Rat} (ha : 0 < a) (n : Nat) :
    0 < powR a n := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ]; exact Rat.mul_pos ha ih

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have h := Rat.mul_le_mul_of_nonneg_left ih ha0
    grind

theorem powR_eq_zero_iff {a : Rat} {n : Nat} (hn : 0 < n) :
    powR a n = 0 ↔ a = 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [powR_succ]
    constructor
    · intro h
      cases Rat.mul_eq_zero.mp h with
      | inl h1 => exact h1
      | inr h1 =>
        by_cases hk : k = 0
        · rw [hk] at h1; grind [powR]
        · exact (ih (by omega)).mp h1
    · intro h; rw [h]; grind

theorem absR_powR (a : Rat) (n : Nat) :
    absR (powR a n) = powR (absR a) n := by
  induction n with
  | zero => rw [powR_zero, powR_zero, absR_of_nonneg (by grind)]
  | succ k ih => rw [powR_succ, powR_succ, absR_mul, ih]

theorem powR_add (a : Rat) (m n : Nat) :
    powR a (m + n) = powR a m * powR a n := by
  induction m with
  | zero => grind [powR]
  | succ k ih =>
    have h : k + 1 + n = (k + n) + 1 := by omega
    rw [h, powR_succ, powR_succ, ih]
    grind

theorem powR_le_of_le_add {a : Rat} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (m n : Nat) :
    powR a (m + n) ≤ powR a m := by
  rw [powR_add]
  have h1 := powR_nonneg ha0 m
  have h2 := powR_le_one ha0 ha1 n
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 h1
  grind

theorem bernoulli {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    1 + n * x ≤ powR (1 + x) n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [hcast]
    have hnn := nat_cast_nonneg k
    have h1 := Rat.mul_le_mul_of_nonneg_left ih
      (show (0 : Rat) ≤ 1 + x by grind)
    have h2 : (0 : Rat) ≤ k * (x * x) :=
      Rat.mul_nonneg hnn (sq_nonneg x)
    have hexp : (1 + x) * (1 + k * x)
        = 1 + ((k : Rat) + 1) * x + k * (x * x) := by
      grind
    grind

theorem powR_inv {r : Rat} (hr0 : 0 < r) (n : Nat) :
    powR (1 / r) n = 1 / powR r n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ, powR_succ, ih]
    have hp := powR_pos hr0 k
    grind

theorem powR_decay_bound {r : Rat} (hr0 : 0 < r)
    (hr1 : r < 1) (n : Nat) :
    powR r n ≤ 1 / (1 + n * ((1 - r) / r)) := by
  have hx : (0 : Rat) ≤ (1 - r) / r :=
    div_nonneg_of_nonneg_of_pos (by grind) hr0
  have hb := bernoulli hx n
  have hbase : (1 : Rat) + (1 - r) / r = 1 / r := by grind
  rw [hbase] at hb
  rw [powR_inv hr0 n] at hb
  have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
    have h := Rat.mul_nonneg (nat_cast_nonneg n) hx
    grind
  have hp := powR_pos hr0 n
  have hle : (1 + n * ((1 - r) / r)) * powR r n ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right hb
      (by grind : (0 : Rat) ≤ powR r n)
    have e1 : 1 / powR r n * powR r n = 1 := by grind
    grind
  by_cases hc : powR r n
      ≤ 1 / (1 + n * ((1 - r) / r))
  · exact hc
  · exfalso
    have hlt : 1 / (1 + n * ((1 - r) / r)) < powR r n := by
      grind
    rw [Rat.div_lt_iff hden] at hlt
    grind

theorem powR_tendsto_zero {r : Rat} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, powR r n < eps := by
  by_cases hM : r = 0
  · exact ⟨1, by rw [hM]; grind [powR]⟩
  · have hrpos : 0 < r := by grind
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((1 / eps) / ((1 - r) / r))
    refine ⟨n, ?_⟩
    have hb := powR_decay_bound hrpos hr1 n
    have hx : (0 : Rat) < (1 - r) / r :=
      div_pos_of_pos_of_pos (by grind) hrpos
    have hgt : 1 / eps < n * ((1 - r) / r) := by
      rw [Rat.div_lt_iff hx] at hn
      have h := (Rat.mul_lt_mul_right hx).mpr hn
      grind
    have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
      have h := Rat.mul_nonneg (nat_cast_nonneg n)
        (by grind : (0 : Rat) ≤ (1 - r) / r)
      grind
    have hlt : 1 / (1 + n * ((1 - r) / r)) < eps := by
      rw [Rat.div_lt_iff hden]
      have h1 : (1 : Rat) / eps < 1 + n * ((1 - r) / r) := by
        grind
      rw [Rat.div_lt_iff heps] at h1
      grind
    grind


theorem div_lt_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b < c / d ↔ a * d < c * b := by
  rw [Rat.div_lt_iff hb]
  have e : c / d * b = (c * b) / d := by
    have hdne : d ≠ 0 := by grind
    grind
  rw [e, Rat.lt_div_iff hd]

theorem div_le_div_of_pos {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) : a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    by_cases he : a / b = c / d
    · have hbne : b ≠ 0 := by grind
      have hdne : d ≠ 0 := by grind
      have : a * d = c * b := by grind
      grind
    · have hlt : a / b < c / d := by grind
      have := (div_lt_div_of_pos hb hd).mp hlt
      grind
  · intro h
    by_cases he : a * d = c * b
    · have hbne : b ≠ 0 := by grind
      have hdne : d ≠ 0 := by grind
      have : a / b = c / d := by grind
      grind
    · have hlt : a * d < c * b := by grind
      have := (div_lt_div_of_pos hb hd).mpr hlt
      grind


theorem neg_div_of_pos {x d : Rat} (hd : 0 < d) :
    (-x) / d = -(x / d) := by
  have hne : d ≠ 0 := by grind
  grind

theorem div_nonpos_of_nonpos_of_pos {a d : Rat}
    (ha : a ≤ 0) (hd : 0 < d) : a / d ≤ 0 := by
  have h2 := div_nonneg_of_nonneg_of_pos
    (show (0 : Rat) ≤ -a by grind) hd
  rw [neg_div_of_pos hd] at h2
  grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    by_cases he : a = b / c
    · have h2 : a * c = b := by
        rw [he]
        exact Rat.div_mul_cancel (by grind)
      grind
    · have hlt : a < b / c := by grind
      rw [Rat.lt_div_iff hc] at hlt
      grind
  · intro h
    by_cases he : a * c = b
    · have h2 : a = b / c := by
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a * c < b := by grind
      have h3 := (Rat.lt_div_iff hc).mpr hlt
      grind

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    by_cases he : a / c = b
    · have h2 : a = b * c := by
        have h3 := congrArg (fun x => x * c) he
        rw [Rat.div_mul_cancel (by grind : c ≠ 0)] at h3
        exact h3
      grind
    · have hlt : a / c < b := by grind
      rw [Rat.div_lt_iff hc] at hlt
      grind
  · intro h
    by_cases he : a = b * c
    · have h2 : a / c = b := by
        rw [he]
        have hne : c ≠ 0 := by grind
        grind
      grind
    · have hlt : a < b * c := by grind
      have h3 := (Rat.div_lt_iff hc).mpr hlt
      grind



/-! ## Square helpers -/

theorem absR_add_le (a b : Rat) :
    absR (a + b) ≤ absR a + absR b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [absR_of_nonneg ha, absR_of_nonneg hb,
      absR_of_nonneg (show (0 : Rat) ≤ a + b by grind)]
    grind
  · rw [absR_of_nonneg ha,
      absR_of_nonpos (a := b) (by grind)]
    by_cases hab : 0 ≤ a + b
    · rw [absR_of_nonneg hab]; grind
    · rw [absR_of_nonpos (a := a + b) (by grind)]; grind
  · rw [absR_of_nonpos (a := a) (by grind),
      absR_of_nonneg hb]
    by_cases hab : 0 ≤ a + b
    · rw [absR_of_nonneg hab]; grind
    · rw [absR_of_nonpos (a := a + b) (by grind)]; grind
  · rw [absR_of_nonpos (a := a) (by grind),
      absR_of_nonpos (a := b) (by grind),
      absR_of_nonpos (a := a + b) (by grind)]
    grind

theorem sq_pos_of_pos {a : Rat} (ha : 0 < a) :
    0 < a * a :=
  Rat.mul_pos ha ha

theorem sq_lt_sq {a b : Rat} (ha : 0 ≤ a)
    (h : a < b) : a * a < b * b := by
  have h1 : a * a ≤ a * b :=
    Rat.mul_le_mul_of_nonneg_left (by grind) ha
  have h2 : a * b < b * b :=
    Rat.mul_lt_mul_of_pos_right h (by grind)
  grind

theorem sq_le_sq {a b : Rat} (ha : 0 ≤ a)
    (h : a ≤ b) : a * a ≤ b * b := by
  by_cases he : a = b
  · rw [he]; grind
  · have := sq_lt_sq ha (show a < b by grind)
    grind

theorem sq_eq_of_pos {a b : Rat} (ha : 0 < a)
    (hb : 0 < b) (h : a * a = b * b) : a = b := by
  by_cases hlt : a < b
  · have := sq_lt_sq (by grind) hlt; grind
  · by_cases hgt : b < a
    · have := sq_lt_sq (by grind) hgt; grind
    · grind

theorem one_lt_sq {a : Rat} (h : 1 < a) :
    1 < a * a := by
  have := sq_lt_sq (show (0 : Rat) ≤ 1 by grind) h
  grind

theorem sq_lt_one {a : Rat} (ha : 0 ≤ a)
    (h : a < 1) : a * a < 1 := by
  have := sq_lt_sq ha h
  grind

theorem div_lt_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c < b ↔ a < b * c := by
  rw [Rat.div_lt_iff hc]


/-! ## Candidate definitions -/


/-! ## Candidate definitions -/

/-- Sharp mean-squared displacement: declared coefficient
times declared time. -/
@[expose] def sharpMsd (a t : Rat) : Rat := a * t

/-- Candidate readout: intercept sigma squared plus the
sharp line. -/
@[expose] def msd (a sigma t : Rat) : Rat :=
  sigma * sigma + a * t

/-- Width excess over sharp, constant in time. -/
@[expose] def excess (sigma : Rat) : Rat := sigma * sigma

/-- Fractional excess over the sharp readout. -/
@[expose] def fracExcess (a sigma t : Rat) : Rat :=
  (sigma * sigma) / (a * t)

/-- Slope between two readouts. -/
@[expose] def slope (y1 y2 t1 t2 : Rat) : Rat :=
  (y2 - y1) / (t2 - t1)

/-- Intercept recovered from two readouts. -/
@[expose] def intercept (y1 y2 t1 t2 : Rat) : Rat :=
  (y1 * t2 - y2 * t1) / (t2 - t1)

/-- Time at which the readout attains a declared target. -/
@[expose] def critTime (a sigma Y : Rat) : Rat :=
  (Y - sigma * sigma) / a

/-- Coefficient recovered from width, time, and readout. -/
@[expose] def recoveredCoeff (sigma t y : Rat) : Rat :=
  (y - sigma * sigma) / t

/-- Discrete walk: intercept plus one declared step
increment per step. -/
@[expose] def walk (a sigma h : Rat) : Nat → Rat
  | 0 => sigma * sigma
  | n + 1 => walk a sigma h n + a * h

/-- Accumulated walk readout over the first steps. -/
@[expose] def walkSum (a sigma h : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => walkSum a sigma h n + walk a sigma h n

/-! ## Intercept and excess -/

theorem sharpMsd_def (a t : Rat) : sharpMsd a t = a * t := rfl

theorem msd_def (a sigma t : Rat) :
    msd a sigma t = sigma * sigma + a * t := rfl

theorem excess_def (sigma : Rat) :
    excess sigma = sigma * sigma := rfl

theorem msd_zero_time (a sigma : Rat) :
    msd a sigma 0 = sigma * sigma := by
  unfold msd; grind

theorem msd_zero_width (a t : Rat) :
    msd a 0 t = sharpMsd a t := by
  unfold msd sharpMsd; grind

theorem sharp_zero_time (a : Rat) : sharpMsd a 0 = 0 := by
  unfold sharpMsd; grind

theorem sharp_zero_coeff (t : Rat) : sharpMsd 0 t = 0 := by
  unfold sharpMsd; grind

theorem excess_exact (a sigma t : Rat) :
    msd a sigma t - sharpMsd a t = excess sigma := by
  unfold msd sharpMsd excess; grind

theorem msd_eq_sharp_add_excess (a sigma t : Rat) :
    msd a sigma t = sharpMsd a t + excess sigma := by
  unfold msd sharpMsd excess; grind

theorem excess_nonneg (sigma : Rat) : 0 ≤ excess sigma :=
  sq_nonneg sigma

theorem excess_pos {sigma : Rat} (hs : 0 < sigma) :
    0 < excess sigma := sq_pos_of_pos hs

theorem sharp_pos {a t : Rat} (ha : 0 < a) (ht : 0 < t) :
    0 < sharpMsd a t := Rat.mul_pos ha ht

theorem sharp_nonneg {a t : Rat} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ sharpMsd a t := Rat.mul_nonneg ha ht

theorem msd_pos {a sigma t : Rat} (ha : 0 < a) (ht : 0 < t)
    (_hs : 0 ≤ sigma) : 0 < msd a sigma t := by
  have h1 : 0 < a * t := Rat.mul_pos ha ht
  have h2 : 0 ≤ sigma * sigma := sq_nonneg sigma
  unfold msd; grind

theorem msd_nonneg {a sigma t : Rat} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ msd a sigma t := by
  have h1 : 0 ≤ a * t := Rat.mul_nonneg ha ht
  have h2 : 0 ≤ sigma * sigma := sq_nonneg sigma
  unfold msd; grind

theorem msd_gt_sharp {a sigma t : Rat} (hs : 0 < sigma) :
    sharpMsd a t < msd a sigma t := by
  have h2 : 0 < sigma * sigma := sq_pos_of_pos hs
  unfold msd sharpMsd; grind

theorem msd_ge_sharp (a sigma t : Rat) :
    sharpMsd a t ≤ msd a sigma t := by
  have h2 : 0 ≤ sigma * sigma := sq_nonneg sigma
  unfold msd sharpMsd; grind

theorem msd_eq_sharp_iff {a sigma t : Rat} :
    msd a sigma t = sharpMsd a t ↔ sigma = 0 := by
  constructor
  · intro h
    by_cases hz : sigma = 0
    · exact hz
    · have h2 : 0 < sigma * sigma := by
        by_cases hpos : 0 < sigma
        · exact sq_pos_of_pos hpos
        · have h3 := sq_pos_of_pos (show 0 < -sigma by grind)
          grind
      unfold msd sharpMsd at h; grind
  · intro h; rw [h]; exact msd_zero_width a t

theorem excess_const_time (a sigma t1 t2 : Rat) :
    msd a sigma t1 - sharpMsd a t1
      = msd a sigma t2 - sharpMsd a t2 := by
  rw [excess_exact, excess_exact]

/-! ## Ordering -/

theorem msd_mono_width {a s1 s2 t : Rat} (h1 : 0 ≤ s1)
    (h : s1 < s2) : msd a s1 t < msd a s2 t := by
  have hsq : s1 * s1 < s2 * s2 := sq_lt_sq h1 h
  unfold msd; grind

theorem msd_mono_width_le {a s1 s2 t : Rat} (h1 : 0 ≤ s1)
    (h : s1 ≤ s2) : msd a s1 t ≤ msd a s2 t := by
  have hsq : s1 * s1 ≤ s2 * s2 := sq_le_sq h1 h
  unfold msd; grind

theorem msd_mono_coeff {a1 a2 sigma t : Rat} (ht : 0 < t)
    (h : a1 < a2) : msd a1 sigma t < msd a2 sigma t := by
  have h1 : a1 * t < a2 * t :=
    Rat.mul_lt_mul_of_pos_right h ht
  unfold msd; grind

theorem msd_mono_coeff_le {a1 a2 sigma t : Rat} (ht : 0 ≤ t)
    (h : a1 ≤ a2) : msd a1 sigma t ≤ msd a2 sigma t := by
  have h1 : a1 * t ≤ a2 * t :=
    Rat.mul_le_mul_of_nonneg_right h ht
  unfold msd; grind

theorem msd_mono_time {a sigma t1 t2 : Rat} (ha : 0 < a)
    (h : t1 < t2) : msd a sigma t1 < msd a sigma t2 := by
  have h1 : a * t1 < a * t2 :=
    Rat.mul_lt_mul_of_pos_left h ha
  unfold msd; grind

theorem msd_mono_time_le {a sigma t1 t2 : Rat} (ha : 0 ≤ a)
    (h : t1 ≤ t2) : msd a sigma t1 ≤ msd a sigma t2 := by
  have h1 : a * t1 ≤ a * t2 :=
    Rat.mul_le_mul_of_nonneg_left h ha
  unfold msd; grind

theorem msd_eq_width {a s1 s2 t : Rat} (h1 : 0 ≤ s1)
    (h2 : 0 ≤ s2) (h : msd a s1 t = msd a s2 t) : s1 = s2 := by
  have hsq : s1 * s1 = s2 * s2 := by
    unfold msd at h; grind
  by_cases hz : s1 = 0
  · rw [hz] at hsq
    by_cases hz2 : s2 = 0
    · grind
    · have := sq_pos_of_pos (show 0 < s2 by grind); grind
  · have hs2 : 0 < s2 := by
      by_cases hz2 : s2 = 0
      · rw [hz2] at hsq
        have := sq_pos_of_pos (show 0 < s1 by grind); grind
      · grind
    exact sq_eq_of_pos (by grind) hs2 hsq

theorem msd_eq_coeff {a1 a2 sigma t : Rat} (ht : t ≠ 0)
    (h : msd a1 sigma t = msd a2 sigma t) : a1 = a2 := by
  unfold msd at h; grind

theorem msd_eq_time {a sigma t1 t2 : Rat} (ha : a ≠ 0)
    (h : msd a sigma t1 = msd a sigma t2) : t1 = t2 := by
  unfold msd at h; grind

theorem msd_diff_time (a sigma t1 t2 : Rat) :
    msd a sigma t2 - msd a sigma t1 = a * (t2 - t1) := by
  unfold msd; grind

theorem msd_diff_width (a s1 s2 t : Rat) :
    msd a s2 t - msd a s1 t = s2 * s2 - s1 * s1 := by
  unfold msd; grind

theorem msd_diff_coeff (a1 a2 sigma t : Rat) :
    msd a2 sigma t - msd a1 sigma t = (a2 - a1) * t := by
  unfold msd; grind

theorem two_sector_diff (a1 a2 sigma t : Rat) :
    msd a1 sigma t - msd a2 sigma t = (a1 - a2) * t := by
  unfold msd; grind

/-! ## Fractional excess -/

theorem fracExcess_pos {a sigma t : Rat} (ha : 0 < a)
    (hs : 0 < sigma) (ht : 0 < t) :
    0 < fracExcess a sigma t := by
  have h1 : 0 < a * t := Rat.mul_pos ha ht
  have h2 : 0 < sigma * sigma := sq_pos_of_pos hs
  unfold fracExcess
  exact div_pos_of_pos_of_pos h2 h1

theorem fracExcess_nonneg {a sigma t : Rat} (ha : 0 < a)
    (ht : 0 < t) : 0 ≤ fracExcess a sigma t := by
  have h1 : 0 < a * t := Rat.mul_pos ha ht
  have h2 : 0 ≤ sigma * sigma := sq_nonneg sigma
  unfold fracExcess
  exact div_nonneg_of_nonneg_of_pos h2 h1

theorem msd_eq_sharp_mul_one_add_frac {a sigma t : Rat}
    (ha : 0 < a) (ht : 0 < t) :
    msd a sigma t
      = sharpMsd a t * (1 + fracExcess a sigma t) := by
  have hne : a * t ≠ 0 := by
    have h1 : 0 < a * t := Rat.mul_pos ha ht; grind
  unfold msd sharpMsd fracExcess; grind

theorem fracExcess_lt_one {a sigma t : Rat} (ha : 0 < a)
    (ht : 0 < t) (h : sigma * sigma < a * t) :
    fracExcess a sigma t < 1 := by
  have h1 : 0 < a * t := Rat.mul_pos ha ht
  unfold fracExcess
  rw [Rat.div_lt_iff h1]; grind

theorem fracExcess_eq_one {a sigma : Rat} (ha : 0 < a)
    (hs : 0 < sigma) :
    fracExcess a sigma ((sigma * sigma) / a) = 1 := by
  have hne : a ≠ 0 := by grind
  have h2 : 0 < sigma * sigma := sq_pos_of_pos hs
  have hne2 : sigma * sigma ≠ 0 := by grind
  unfold fracExcess; grind

theorem msd_double_at_frac_one {a sigma : Rat} (ha : 0 < a)
    (_hs : 0 < sigma) :
    msd a sigma ((sigma * sigma) / a) = 2 * (sigma * sigma) := by
  have hne : a ≠ 0 := by grind
  unfold msd; grind

theorem fracExcess_anti_time {a sigma t1 t2 : Rat}
    (ha : 0 < a) (hs : 0 < sigma) (h1 : 0 < t1)
    (h : t1 < t2) :
    fracExcess a sigma t2 < fracExcess a sigma t1 := by
  have hat1 : 0 < a * t1 := Rat.mul_pos ha h1
  have hat2 : 0 < a * t2 := Rat.mul_pos ha (by grind)
  have hsq : 0 < sigma * sigma := sq_pos_of_pos hs
  have hkey : sigma * sigma * (a * t1)
      < sigma * sigma * (a * t2) :=
    Rat.mul_lt_mul_of_pos_left
      (Rat.mul_lt_mul_of_pos_left h ha) hsq
  unfold fracExcess
  rw [div_lt_div_of_pos hat2 hat1]
  grind

theorem fracExcess_mono_width {a s1 s2 t : Rat} (ha : 0 < a)
    (ht : 0 < t) (h1 : 0 ≤ s1) (h : s1 < s2) :
    fracExcess a s1 t < fracExcess a s2 t := by
  have hat : 0 < a * t := Rat.mul_pos ha ht
  have hsq : s1 * s1 < s2 * s2 := sq_lt_sq h1 h
  unfold fracExcess
  rw [Rat.div_lt_iff hat, Rat.div_mul_cancel (by grind : a * t ≠ 0)]
  exact hsq

/-! ## Slope and intercept identification -/

theorem slope_msd {a sigma t1 t2 : Rat} (h : t1 < t2) :
    slope (msd a sigma t1) (msd a sigma t2) t1 t2 = a := by
  have hne : t2 - t1 ≠ 0 := by grind
  unfold slope msd; grind

theorem intercept_msd {a sigma t1 t2 : Rat} (h : t1 < t2) :
    intercept (msd a sigma t1) (msd a sigma t2) t1 t2
      = sigma * sigma := by
  have hne : t2 - t1 ≠ 0 := by grind
  unfold intercept msd; grind

theorem slope_const_pair {a sigma t1 t2 t3 : Rat}
    (h1 : t1 < t2) (h2 : t2 < t3) :
    slope (msd a sigma t1) (msd a sigma t2) t1 t2
      = slope (msd a sigma t2) (msd a sigma t3) t2 t3 := by
  rw [slope_msd h1, slope_msd h2]

theorem intercept_const_pair {a sigma t1 t2 t3 : Rat}
    (h1 : t1 < t2) (h2 : t2 < t3) :
    intercept (msd a sigma t1) (msd a sigma t2) t1 t2
      = intercept (msd a sigma t2) (msd a sigma t3) t2 t3 := by
  rw [intercept_msd h1, intercept_msd h2]

theorem intercept_nonneg {a sigma t1 t2 : Rat} (h : t1 < t2) :
    0 ≤ intercept (msd a sigma t1) (msd a sigma t2) t1 t2 := by
  rw [intercept_msd h]; exact sq_nonneg sigma

theorem readout_reconstruct {a sigma t1 t2 t : Rat}
    (h : t1 < t2) :
    intercept (msd a sigma t1) (msd a sigma t2) t1 t2
        + slope (msd a sigma t1) (msd a sigma t2) t1 t2 * t
      = msd a sigma t := by
  rw [intercept_msd h, slope_msd h]
  unfold msd; grind

/-! ## Target time and recovered coefficient -/

theorem critTime_pos {a sigma Y : Rat} (ha : 0 < a)
    (hY : sigma * sigma < Y) : 0 < critTime a sigma Y := by
  unfold critTime
  exact div_pos_of_pos_of_pos (by grind) ha

theorem msd_critTime {a sigma Y : Rat} (ha : 0 < a) :
    msd a sigma (critTime a sigma Y) = Y := by
  have hne : a ≠ 0 := by grind
  unfold msd critTime; grind

theorem msd_lt_iff_time_lt_crit {a sigma Y t : Rat}
    (ha : 0 < a) :
    msd a sigma t < Y ↔ t < critTime a sigma Y := by
  unfold msd critTime
  rw [Rat.lt_div_iff ha]
  constructor <;> intro h <;> grind

theorem msd_eq_iff_time_eq_crit {a sigma Y t : Rat}
    (ha : 0 < a) :
    msd a sigma t = Y ↔ t = critTime a sigma Y := by
  have hne : a ≠ 0 := by grind
  unfold msd critTime
  constructor <;> intro h <;> grind

theorem msd_gt_iff_crit_lt_time {a sigma Y t : Rat}
    (ha : 0 < a) :
    Y < msd a sigma t ↔ critTime a sigma Y < t := by
  unfold msd critTime
  rw [Rat.div_lt_iff ha]
  constructor <;> intro h <;> grind

theorem recoveredCoeff_msd {a sigma t : Rat} (ht : 0 < t) :
    recoveredCoeff sigma t (msd a sigma t) = a := by
  have hne : t ≠ 0 := by grind
  unfold recoveredCoeff msd; grind

theorem msd_recoveredCoeff {sigma t y : Rat} (ht : 0 < t) :
    msd (recoveredCoeff sigma t y) sigma t = y := by
  have hne : t ≠ 0 := by grind
  unfold msd recoveredCoeff; grind

theorem recoveredCoeff_pos {sigma t y : Rat} (ht : 0 < t)
    (hy : sigma * sigma < y) :
    0 < recoveredCoeff sigma t y := by
  unfold recoveredCoeff
  exact div_pos_of_pos_of_pos (by grind) ht

/-! ## Ratios -/

theorem ratio_gt_one {a sigma t1 t2 : Rat} (ha : 0 < a)
    (hs : 0 ≤ sigma) (h1 : 0 < t1) (h : t1 < t2) :
    1 < msd a sigma t2 / msd a sigma t1 := by
  have hm1 : 0 < msd a sigma t1 := msd_pos ha h1 hs
  rw [Rat.lt_div_iff hm1]
  have := msd_mono_time (sigma := sigma) ha h
  grind

theorem ratio_lt_sharp_ratio {a sigma t1 t2 : Rat}
    (ha : 0 < a) (hs : 0 < sigma) (h1 : 0 < t1)
    (h : t1 < t2) :
    msd a sigma t2 / msd a sigma t1 < t2 / t1 := by
  have hm1 : 0 < msd a sigma t1 :=
    msd_pos ha h1 (by grind)
  have hsq : 0 < sigma * sigma := sq_pos_of_pos hs
  have hkey : sigma * sigma * t1 < sigma * sigma * t2 :=
    Rat.mul_lt_mul_of_pos_left h hsq
  rw [div_lt_div_of_pos hm1 h1]
  unfold msd; grind

theorem ratio_closure {a sigma t1 t2 t3 : Rat} (ha : 0 < a)
    (hs : 0 ≤ sigma) (h1 : 0 < t1) (h2 : 0 < t2)
    (h3 : 0 < t3) :
    (msd a sigma t2 / msd a sigma t1)
        * (msd a sigma t3 / msd a sigma t2)
        * (msd a sigma t1 / msd a sigma t3) = 1 := by
  have hm1 : msd a sigma t1 ≠ 0 := by
    have := msd_pos ha h1 hs; grind
  have hm2 : msd a sigma t2 ≠ 0 := by
    have := msd_pos ha h2 hs; grind
  have hm3 : msd a sigma t3 ≠ 0 := by
    have := msd_pos ha h3 hs; grind
  grind

theorem diff_ratio {a sigma t1 t2 t3 : Rat} (ha : 0 < a)
    (h1 : t1 < t2) (_h2 : t2 < t3) :
    (msd a sigma t3 - msd a sigma t2)
        / (msd a sigma t2 - msd a sigma t1)
      = (t3 - t2) / (t2 - t1) := by
  have hne1 : t2 - t1 ≠ 0 := by grind
  have hne2 : a ≠ 0 := by grind
  unfold msd; grind

/-! ## Discrete walk closed forms -/

theorem walk_zero (a sigma h : Rat) :
    walk a sigma h 0 = sigma * sigma := rfl

theorem walk_succ (a sigma h : Rat) (n : Nat) :
    walk a sigma h (n + 1) = walk a sigma h n + a * h := rfl

theorem walk_closed (a sigma h : Rat) (n : Nat) :
    walk a sigma h n
      = sigma * sigma + (n : Rat) * (a * h) := by
  induction n with
  | zero =>
    show sigma * sigma
        = sigma * sigma + ((0 : Nat) : Rat) * (a * h)
    simp; grind
  | succ k ih =>
    have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    show walk a sigma h k + a * h = _
    rw [ih, hcast]; grind

theorem walkSum_zero (a sigma h : Rat) :
    walkSum a sigma h 0 = 0 := rfl

theorem walkSum_succ (a sigma h : Rat) (n : Nat) :
    walkSum a sigma h (n + 1)
      = walkSum a sigma h n + walk a sigma h n := rfl

theorem walkSum_closed (a sigma h : Rat) (n : Nat) :
    2 * walkSum a sigma h n
      = 2 * (n : Rat) * (sigma * sigma)
        + a * h * (n : Rat) * ((n : Rat) - 1) := by
  induction n with
  | zero =>
    show 2 * (0 : Rat)
        = 2 * ((0 : Nat) : Rat) * (sigma * sigma)
          + a * h * ((0 : Nat) : Rat)
            * (((0 : Nat) : Rat) - 1)
    simp; grind
  | succ k ih =>
    have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    show 2 * (walkSum a sigma h k + walk a sigma h k) = _
    rw [walk_closed, hcast]
    grind

theorem walkSum_excess (a sigma h : Rat) (n : Nat) :
    walkSum a sigma h n - walkSum a 0 h n
      = (n : Rat) * (sigma * sigma) := by
  have h1 := walkSum_closed a sigma h n
  have h2 := walkSum_closed a 0 h n
  grind


theorem msd_add_time_excess (a sigma t1 t2 : Rat) :
    msd a sigma t1 + msd a sigma t2
      = msd a sigma (t1 + t2) + sigma * sigma := by
  unfold msd; grind

theorem fracExcess_anti_coeff {a1 a2 sigma t : Rat}
    (ha1 : 0 < a1) (h : a1 < a2) (hs : 0 < sigma)
    (ht : 0 < t) :
    fracExcess a2 sigma t < fracExcess a1 sigma t := by
  have hsq : 0 < sigma * sigma := sq_pos_of_pos hs
  have hkey : sigma * sigma * (a1 * t)
      < sigma * sigma * (a2 * t) :=
    Rat.mul_lt_mul_of_pos_left
      (Rat.mul_lt_mul_of_pos_right h ht) hsq
  unfold fracExcess
  rw [div_lt_div_of_pos (Rat.mul_pos (by grind) ht)
    (Rat.mul_pos ha1 ht)]
  grind

theorem two_sector_crossing {a1 a2 s1 s2 : Rat}
    (h : a1 ≠ a2) :
    msd a1 s1 ((s2 * s2 - s1 * s1) / (a1 - a2))
      = msd a2 s2 ((s2 * s2 - s1 * s1) / (a1 - a2)) := by
  have hne : a1 - a2 ≠ 0 := by grind
  unfold msd; grind

theorem critTime_mono_target {a sigma Y1 Y2 : Rat}
    (ha : 0 < a) (h : Y1 < Y2) :
    critTime a sigma Y1 < critTime a sigma Y2 := by
  unfold critTime
  have hne : a ≠ 0 := by intro he; rw [he] at ha; grind
  rw [Rat.div_lt_iff ha, Rat.div_mul_cancel hne]
  grind


theorem ne_of_pos {x : Rat} (h : 0 < x) : x ≠ 0 := by
  intro he
  rw [he] at h
  exact absurd h (by grind)

theorem nat_cast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < n := by
  have h := nat_cast_nonneg n
  by_cases heq : (n : Rat) = 0
  · cases n with
    | zero => omega
    | succ k =>
      have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
        simp
      rw [hcast] at heq
      have hk := nat_cast_nonneg k
      grind
  · grind

/-- Main: intercept_exact. -/
theorem intercept_exact {a sigma t : Rat} (ha : 0 < a) (_ht : 0 < t) (hs : 0 < sigma) :
    msd a sigma 0 = sigma * sigma ∧
      msd a sigma t - sharpMsd a t = excess sigma ∧
      sharpMsd a t < msd a sigma t ∧
      (∀ t2 : Rat, msd a sigma t2 - sharpMsd a t2 = excess sigma) ∧
      msd a sigma ((sigma * sigma) / a) = 2 * (sigma * sigma) ∧
      fracExcess a sigma ((sigma * sigma) / a) = 1 := by
  exact ⟨msd_zero_time a sigma,
    excess_exact a sigma t,
    msd_gt_sharp hs,
    fun t2 => excess_exact a sigma t2,
    msd_double_at_frac_one ha hs,
    fracExcess_eq_one ha hs⟩

/-- Main: readout_ordering. -/
theorem readout_ordering {a s1 s2 t a2 t2 : Rat} (ha : 0 < a) (ht : 0 < t) (hs1 : 0 ≤ s1) (hs : s1 <
    s2) (ha2 : a < a2) (ht2 : t < t2) :
    msd a s1 t < msd a s2 t ∧
      msd a s1 t < msd a2 s1 t ∧
      msd a s1 t < msd a s1 t2 ∧
      (msd a s1 t = msd a s2 t → s1 = s2) ∧
      fracExcess a s1 t < fracExcess a s2 t := by
  exact ⟨msd_mono_width hs1 hs,
    msd_mono_coeff ht ha2,
    msd_mono_time ha ht2,
    fun h => msd_eq_width hs1 (by grind) h,
    fracExcess_mono_width ha ht hs1 hs⟩

/-- Main: target_time_exact. -/
theorem target_time_exact {a sigma Y : Rat} (ha : 0 < a) (hY : sigma * sigma < Y) :
    0 < critTime a sigma Y ∧
      msd a sigma (critTime a sigma Y) = Y ∧
      (∀ t : Rat, msd a sigma t < Y ↔ t < critTime a sigma Y) ∧
      (∀ t : Rat, msd a sigma t = Y ↔ t = critTime a sigma Y) ∧
      (∀ t : Rat, Y < msd a sigma t ↔ critTime a sigma Y < t) := by
  exact ⟨critTime_pos ha hY,
    msd_critTime ha,
    fun t => msd_lt_iff_time_lt_crit ha,
    fun t => msd_eq_iff_time_eq_crit ha,
    fun t => msd_gt_iff_crit_lt_time ha⟩

/-- Main: ratio_closure_exact. -/
theorem ratio_closure_exact {a sigma t1 t2 t3 : Rat} (ha : 0 < a) (hs : 0 < sigma) (h1 : 0 < t1)
    (h12 : t1 < t2) (h23 : t2 < t3) :
    1 < msd a sigma t2 / msd a sigma t1 ∧
      msd a sigma t2 / msd a sigma t1 < t2 / t1 ∧
      (msd a sigma t2 / msd a sigma t1) * (msd a sigma t3 / msd a sigma t2) * (msd a sigma t1 / msd
        a sigma t3) = 1 ∧
      (msd a sigma t3 - msd a sigma t2) / (msd a sigma t2 - msd a sigma t1) = (t3 - t2) / (t2 - t1)
        ∧
      slope (msd a sigma t1) (msd a sigma t2) t1 t2 = slope (msd a sigma t2) (msd a sigma t3) t2 t3
        ∧
      intercept (msd a sigma t1) (msd a sigma t2) t1 t2 = intercept (msd a sigma t2) (msd a sigma
        t3) t2 t3 := by
  exact ⟨ratio_gt_one ha (by grind) h1 h12,
    ratio_lt_sharp_ratio ha hs h1 h12,
    ratio_closure ha (by grind) h1 (by grind) (by grind),
    diff_ratio ha h12 h23,
    slope_const_pair h12 h23,
    intercept_const_pair h12 h23⟩

/-- Main: width_identification. -/
theorem width_identification {a sigma t1 t2 : Rat} (_ha : 0 < a) (_hs : 0 ≤ sigma) (h1 : 0 < t1) (h
    : t1 < t2) :
    slope (msd a sigma t1) (msd a sigma t2) t1 t2 = a ∧
      intercept (msd a sigma t1) (msd a sigma t2) t1 t2 = sigma * sigma ∧
      0 ≤ intercept (msd a sigma t1) (msd a sigma t2) t1 t2 ∧
      (∀ t : Rat, intercept (msd a sigma t1) (msd a sigma t2) t1 t2 + slope (msd a sigma t1) (msd a
        sigma t2) t1 t2 * t = msd a sigma t) ∧
      recoveredCoeff sigma t1 (msd a sigma t1) = a := by
  exact ⟨slope_msd h,
    intercept_msd h,
    intercept_nonneg h,
    fun t => readout_reconstruct h,
    recoveredCoeff_msd h1⟩

/-- Main: readout_threshold. -/
theorem readout_threshold {a sigma t Y : Rat} (ha : 0 < a) (_ht : 0 < t) (_hs : 0 ≤ sigma) :
    (msd a sigma t < Y ↔ sigma * sigma < Y - a * t) ∧
      (msd a sigma t = Y ↔ sigma * sigma = Y - a * t) ∧
      (Y < msd a sigma t ↔ Y - a * t < sigma * sigma) ∧
      (msd a sigma t < Y ↔ t < critTime a sigma Y) := by
  exact ⟨by unfold msd; constructor <;> intro h <;> grind,
    by unfold msd; constructor <;> intro h <;> grind,
    by unfold msd; constructor <;> intro h <;> grind,
    msd_lt_iff_time_lt_crit ha⟩

/-- Main: accumulation_exact. -/
theorem accumulation_exact {a sigma h : Rat} (_ha : 0 < a) (_hh : 0 < h) (hs : 0 < sigma) :
    walkSum a sigma h 0 = 0 ∧
      (∀ n : Nat, walkSum a sigma h (n + 1) = walkSum a sigma h n + walk a sigma h n) ∧
      (∀ n : Nat, 2 * walkSum a sigma h n = 2 * (n : Rat) * (sigma * sigma) + a * h * (n : Rat) *
        ((n : Rat) - 1)) ∧
      (∀ n : Nat, walkSum a sigma h n - walkSum a 0 h n = (n : Rat) * (sigma * sigma)) ∧
      (∀ n : Nat, 0 < n → walkSum a 0 h n < walkSum a sigma h n) := by
  exact ⟨walkSum_zero a sigma h,
    fun n => walkSum_succ a sigma h n,
    fun n => walkSum_closed a sigma h n,
    fun n => walkSum_excess a sigma h n,
    fun n hn => by have h1 := walkSum_excess a sigma h n; have h2 : 0 < (n : Rat) * (sigma * sigma)
      := Rat.mul_pos (nat_cast_pos hn) (sq_pos_of_pos hs); grind⟩

end

end DiffusionWidthInterface

end LeanPool
