/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import Mathlib.Algebra.Order.Field.Rat
import LeanPool.ColdFrontMeasured.Attenuation
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Casimir interface gap: width softens the boundary force

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity below is either a
declared input variable or falls out of the known
Casimir relation and the specified dynamics. No
values are assigned and no data is invented.

[Casimir's 1948 calculation](https://web.mit.edu/kardar/www/research/seminars/Casimir/Casimir1948.pdf)
gives attraction with an inverse-fourth-power pressure magnitude for ideal parallel
conducting plates. The declared coefficient `k` absorbs the physical constants.
[Lamoreaux's 1997 sphere–plate experiment](https://doi.org/10.1103/PhysRevLett.78.5)
provides qualitative background for the attraction.

The candidate model uses the effective gap `d + sigma` in the pressure
law. With positive separation and width this lowers the pressure and
softens the ratio between two ordered gaps. With a positive reference
separation, a nonunit root readout identifies a unique nonnegative width
when the recovered width is nonnegative. Two such readouts with a common
positive reference gap fit a shared physical width exactly when their
recovered widths agree and are nonnegative.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. The pressure and readout calculations are
exact rational arithmetic. The root readout is a ratio of effective gaps.
-/

namespace LeanPool.CasimirInterfaceGap

public section

/-! ## Rational helpers -/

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

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := Rat.natCast_nonneg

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

/-- The absolute value of a rational deviation. -/
@[expose] def absR (a : Rat) : Rat := a.abs

theorem absR_of_nonneg {a : Rat} (h : 0 ≤ a) : absR a = a := Rat.abs_of_nonneg h

theorem absR_of_nonpos {a : Rat} (h : a ≤ 0) : absR a = -a := Rat.abs_of_nonpos h

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := Rat.abs_nonneg

theorem absR_eq_abs (a : Rat) : absR a = |a| := by
  by_cases h : 0 ≤ a
  · rw [absR_of_nonneg h, abs_of_nonneg h]
  · have hneg := le_of_not_ge h
    rw [absR_of_nonpos hneg, abs_of_nonpos hneg]

theorem le_absR (a : Rat) : a ≤ absR a := by rw [absR_eq_abs]; exact le_abs_self a

theorem neg_le_absR (a : Rat) : -a ≤ absR a := by rw [absR_eq_abs]; exact neg_le_abs a

theorem absR_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < absR a := Rat.abs_pos_iff.mpr h

theorem absR_eq_zero {a : Rat} : absR a = 0 ↔ a = 0 := Rat.abs_eq_zero_iff

theorem absR_neg (x : Rat) : absR (-x) = absR x := Rat.abs_neg

theorem absR_mul (a b : Rat) : absR (a * b) = absR a * absR b := by
  simpa only [absR_eq_abs] using abs_mul a b

/-- Natural powers of a rational relaxation factor. -/
@[expose] def powR (a : Rat) (n : Nat) : Rat := a ^ n

theorem powR_zero (a : Rat) : powR a 0 = 1 := pow_zero a

theorem powR_succ (a : Rat) (n : Nat) : powR a (n + 1) = a * powR a n := by
  simp only [powR, pow_succ, mul_comm]

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) : 0 ≤ powR a n :=
  Rat.pow_nonneg ha

theorem powR_pos {a : Rat} (ha : 0 < a) (n : Nat) : 0 < powR a n :=
  Rat.pow_pos ha

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have h := Rat.mul_le_mul_of_nonneg_left ih ha0
    grind

theorem powR_eq_zero_iff {a : Rat} {n : Nat} (hn : 0 < n) :
    powR a n = 0 ↔ a = 0 := pow_eq_zero_iff (Nat.ne_of_gt hn)

theorem absR_powR (a : Rat) (n : Nat) : absR (powR a n) = powR (absR a) n := by
  simpa only [powR, absR_eq_abs] using abs_pow a n

theorem powR_add (a : Rat) (m n : Nat) :
    powR a (m + n) = powR a m * powR a n := pow_add a m n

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
  by_cases hr : r = 0
  · exact ⟨1, by rw [hr]; grind [powR]⟩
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

/-! ## The candidate: effective gap and pressure -/

/-- The fourth power in the pressure law. -/
@[expose] def pow4 (x : Rat) : Rat := x ^ 4

/-- The third power in the energy law. -/
@[expose] def pow3 (x : Rat) : Rat := x ^ 3

/-- Effective gap: bare separation plus interface width. -/
@[expose] def effGap (d sigma : Rat) : Rat := d + sigma

/-- Candidate pressure: declared coefficient over the
fourth power of the effective gap. -/
@[expose] def pressure (k d sigma : Rat) : Rat :=
  k / pow4 (effGap d sigma)

/-- Sharp-boundary pressure at the bare separation. -/
@[expose] def sharpPressure (k d : Rat) : Rat :=
  k / pow4 d

/-- Suppression of the candidate pressure against the
sharp-boundary pressure. -/
@[expose] def suppression (d sigma : Rat) : Rat :=
  pow4 (d / effGap d sigma)

/-- Root readout across two gaps: the fourth root of
the pressure ratio, stated as a ratio of effective
gaps so no root is ever taken. -/
@[expose] def rootReadout (d1 d2 sigma : Rat) : Rat :=
  effGap d2 sigma / effGap d1 sigma

/-- Width recovered from a root readout. -/
@[expose] def recoveredSigma (d1 d2 q : Rat) : Rat :=
  (d2 - q * d1) / (q - 1)

/-- Candidate energy per area, negative, falling in
magnitude as the effective gap grows. The structural
third is the integral of the inverse fourth power. -/
@[expose] def energy (k d sigma : Rat) : Rat :=
  -(k / (3 * pow3 (effGap d sigma)))

theorem pow4_pos {x : Rat} (hx : 0 < x) : 0 < pow4 x := Rat.pow_pos hx

theorem pow3_pos {x : Rat} (hx : 0 < x) : 0 < pow3 x := Rat.pow_pos hx

theorem pow4_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ pow4 x := Rat.pow_nonneg hx

theorem sq_lt_sq {a b : Rat} (ha : 0 < a) (h : a < b) :
    a * a < b * b := by
  have h1 := Rat.mul_lt_mul_of_pos_left h ha
  have h2 := Rat.mul_lt_mul_of_pos_right h
    (show (0 : Rat) < b by grind)
  grind

theorem sq_le_sq {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h ha
  have h2 := Rat.mul_le_mul_of_nonneg_right h
    (show (0 : Rat) ≤ b by grind)
  grind

theorem pow4_lt_pow4 {a b : Rat} (ha : 0 < a) (h : a < b) :
    pow4 a < pow4 b := pow_lt_pow_left₀ h ha.le (by decide)

theorem pow4_le_pow4 {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    pow4 a ≤ pow4 b := pow_le_pow_left₀ ha h _

theorem pow4_eq_pow4_of_pos {a b : Rat} (ha : 0 < a)
    (hb : 0 < b) : pow4 a = pow4 b ↔ a = b := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun hlt => (pow4_lt_pow4 hb hlt).ne h.symm)
      (le_of_not_gt fun hlt => (pow4_lt_pow4 ha hlt).ne h)
  · rintro rfl
    rfl

theorem pow4_mul (a b : Rat) : pow4 (a * b) = pow4 a * pow4 b := mul_pow a b 4

theorem pow4_div (a b : Rat) : pow4 (a / b) = pow4 a / pow4 b := div_pow a b 4

theorem pow4_one : pow4 1 = 1 := one_pow 4

theorem pow3_lt_pow3 {a b : Rat} (ha : 0 < a) (h : a < b) :
    pow3 a < pow3 b := pow_lt_pow_left₀ h ha.le (by decide)

theorem cancel_right {x y c : Rat} (hc : c ≠ 0) (h : x * c = y * c) : x = y := by
  simpa only [Rat.mul_div_cancel hc] using congrArg (fun z => z / c) h

theorem div_mul_eq {a b c : Rat} (_hb : b ≠ 0) : a / b * c = a * c / b := div_mul_eq_mul_div ..

theorem div_lt_div_of_pos {k a b : Rat} (hk : 0 < k)
    (ha : 0 < a) (h : a < b) : k / b < k / a := by
  have hb : 0 < b := by grind
  have hb0 : b ≠ 0 := by grind
  rw [Rat.lt_div_iff ha]
  have e : k / b * a = k * a / b := by grind
  rw [e, Rat.div_lt_iff hb]
  have hmul := Rat.mul_lt_mul_of_pos_left h hk
  grind

theorem div_le_div_of_pos {k a b : Rat} (hk : 0 < k)
    (ha : 0 < a) (h : a ≤ b) : k / b ≤ k / a := by
  by_cases he : a = b
  · rw [he]
  · have hlt : a < b := by grind
    have := div_lt_div_of_pos (b := b) hk ha hlt
    grind

theorem effGap_pos {d sigma : Rat} (hd : 0 < d)
    (hs : 0 ≤ sigma) : 0 < effGap d sigma := by
  unfold effGap; grind

theorem pressure_pos {k d sigma : Rat} (hk : 0 < k)
    (hd : 0 < d) (hs : 0 ≤ sigma) :
    0 < pressure k d sigma := by
  unfold pressure
  exact div_pos_of_pos_of_pos hk
    (pow4_pos (effGap_pos hd hs))

theorem sharpPressure_pos {k d : Rat} (hk : 0 < k)
    (hd : 0 < d) : 0 < sharpPressure k d := by
  unfold sharpPressure
  exact div_pos_of_pos_of_pos hk (pow4_pos hd)

theorem pressure_eq_sharp_of_sigma_zero (k d : Rat) :
    pressure k d 0 = sharpPressure k d := by
  unfold pressure sharpPressure effGap
  grind

theorem pressure_lt_of_gap_lt {k d1 d2 sigma : Rat}
    (hk : 0 < k) (hd1 : 0 < d1) (hs : 0 ≤ sigma)
    (h : d1 < d2) :
    pressure k d2 sigma < pressure k d1 sigma := by
  unfold pressure effGap
  have he1 : (0 : Rat) < d1 + sigma := by grind
  have hpow := pow4_lt_pow4 he1
    (show d1 + sigma < d2 + sigma by grind)
  exact div_lt_div_of_pos hk (pow4_pos he1) hpow

theorem pressure_lt_of_sigma_lt {k d s1 s2 : Rat}
    (hk : 0 < k) (hd : 0 < d) (hs1 : 0 ≤ s1)
    (h : s1 < s2) :
    pressure k d s2 < pressure k d s1 := by
  unfold pressure effGap
  have he1 : (0 : Rat) < d + s1 := by grind
  have hpow := pow4_lt_pow4 he1
    (show d + s1 < d + s2 by grind)
  exact div_lt_div_of_pos hk (pow4_pos he1) hpow

theorem pressure_le_of_gap_le {k d1 d2 sigma : Rat}
    (hk : 0 < k) (hd1 : 0 < d1) (hs : 0 ≤ sigma)
    (h : d1 ≤ d2) :
    pressure k d2 sigma ≤ pressure k d1 sigma := by
  by_cases he : d1 = d2
  · rw [he]
  · have := pressure_lt_of_gap_lt hk hd1 hs
      (show d1 < d2 by grind)
    grind

theorem suppression_eq {k d sigma : Rat} (hd : 0 < d)
    (hs : 0 ≤ sigma) :
    pressure k d sigma
      = sharpPressure k d * suppression d sigma := by
  unfold pressure sharpPressure suppression effGap
  rw [pow4_div]
  have hd0 : d ≠ 0 := by grind
  have he0 : d + sigma ≠ 0 := by grind
  have hp4d : pow4 d ≠ 0 := by
    have := pow4_pos hd; grind
  have hp4e : pow4 (d + sigma) ≠ 0 := by
    have := pow4_pos (show (0 : Rat) < d + sigma by grind)
    grind
  apply cancel_right hp4e
  rw [Rat.div_mul_cancel hp4e]
  have e : k / pow4 d * (pow4 d / pow4 (d + sigma))
      * pow4 (d + sigma) = k := by
    have h1 := Rat.div_mul_cancel (a := k) hp4d
    have h2 := Rat.div_mul_cancel (a := pow4 d) hp4e
    grind
  grind

theorem suppression_pos {d sigma : Rat} (hd : 0 < d)
    (hs : 0 ≤ sigma) : 0 < suppression d sigma := by
  unfold suppression
  exact pow4_pos
    (div_pos_of_pos_of_pos hd (effGap_pos hd hs))

theorem suppression_lt_one {d sigma : Rat} (hd : 0 < d)
    (hs : 0 < sigma) : suppression d sigma < 1 := by
  unfold suppression effGap
  have hfrac : d / (d + sigma) < 1 := by
    rw [Rat.div_lt_iff (by grind : (0 : Rat) < d + sigma)]
    grind
  have hpos : (0 : Rat) < d / (d + sigma) :=
    div_pos_of_pos_of_pos hd (by grind)
  have h := pow4_lt_pow4 hpos hfrac
  rw [pow4_one] at h
  exact h

private theorem suppression_zero_width {d : Rat} (hd : 0 < d) : suppression d 0 = 1 := by
  simp [suppression, effGap, hd.ne', pow4_one]

theorem suppression_le_one {d sigma : Rat} (hd : 0 < d)
    (hs : 0 ≤ sigma) : suppression d sigma ≤ 1 := by
  rcases hs.eq_or_lt with hzero | hpositive
  · rw [← hzero, suppression_zero_width hd]
  · exact (suppression_lt_one hd hpositive).le

theorem suppression_eq_one_iff {d sigma : Rat}
    (hd : 0 < d) (hs : 0 ≤ sigma) : suppression d sigma = 1 ↔ sigma = 0 := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun hpos => (suppression_lt_one hd hpos).ne h) hs
  · rintro rfl
    exact suppression_zero_width hd

theorem pressure_lt_sharp {k d sigma : Rat} (hk : 0 < k)
    (hd : 0 < d) (hs : 0 < sigma) :
    pressure k d sigma < sharpPressure k d := by
  rw [suppression_eq hd (by grind)]
  have h1 := sharpPressure_pos hk hd
  have h2 := suppression_lt_one hd hs
  have h3 := Rat.mul_lt_mul_of_pos_left h2 h1
  grind

theorem pressure_le_sharp {k d sigma : Rat} (hk : 0 < k)
    (hd : 0 < d) (hs : 0 ≤ sigma) :
    pressure k d sigma ≤ sharpPressure k d := by
  rw [suppression_eq hd hs]
  have h1 := sharpPressure_pos hk hd
  have h2 := suppression_le_one hd hs
  have h3 := Rat.mul_le_mul_of_nonneg_left h2
    (show (0 : Rat) ≤ sharpPressure k d by grind)
  grind

/-! ## Main results: falloff, ratio, identification -/

/-- For a positive coefficient and width and increasing positive gaps,
pressure is positive and decreases with gap. At the smaller gap the positive
width lowers the sharp pressure by the fourth power of the bare-to-effective gap ratio. -/
theorem pressure_falloff_suppression
    {k d d2 s2 : Rat} (hk : 0 < k) (hd : 0 < d)
    (hs : 0 < s2) (hgap : d < d2) :
    0 < pressure k d s2
      ∧ pressure k d2 s2 < pressure k d s2
      ∧ pressure k d s2 < pressure k d 0
      ∧ pressure k d s2
        = sharpPressure k d * suppression d s2
      ∧ suppression d s2 = pow4 (d / (d + s2))
      ∧ suppression d s2 < 1
      ∧ pressure k d s2 < sharpPressure k d
      ∧ pressure k d 0 = sharpPressure k d := by
  refine ⟨pressure_pos hk hd (by grind),
    pressure_lt_of_gap_lt hk hd (by grind) hgap,
    ?_, suppression_eq hd (by grind), rfl,
    suppression_lt_one hd hs,
    pressure_lt_sharp hk hd hs,
    pressure_eq_sharp_of_sigma_zero k d⟩
  have := pressure_lt_of_sigma_lt hk hd (by grind) hs
  grind

theorem pressure_ratio_eq {k d1 d2 sigma : Rat}
    (hk : k ≠ 0) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hs : 0 ≤ sigma) :
    pressure k d1 sigma / pressure k d2 sigma
      = pow4 (rootReadout d1 d2 sigma) := by
  unfold pressure rootReadout effGap
  rw [pow4_div]
  have hp1 : pow4 (d1 + sigma) ≠ 0 := by
    have := pow4_pos (show (0 : Rat) < d1 + sigma by grind)
    grind
  have hp2 : pow4 (d2 + sigma) ≠ 0 := by
    have := pow4_pos (show (0 : Rat) < d2 + sigma by grind)
    grind
  have hdiv : k / pow4 (d2 + sigma) ≠ 0 := by
    by_cases hc : k / pow4 (d2 + sigma) = 0
    · have h := Rat.div_mul_cancel (a := k) hp2
      grind
    · exact hc
  apply cancel_right hdiv
  rw [Rat.div_mul_cancel hdiv]
  have e : pow4 (d2 + sigma) / pow4 (d1 + sigma)
      * (k / pow4 (d2 + sigma))
      = k / pow4 (d1 + sigma) := by
    have h1 := Rat.div_mul_cancel (a := pow4 (d2 + sigma)) hp1
    have h2 := Rat.div_mul_cancel (a := k) hp2
    grind
  grind

theorem rootReadout_pos {d1 d2 sigma : Rat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hs : 0 ≤ sigma) :
    0 < rootReadout d1 d2 sigma := by
  unfold rootReadout
  exact div_pos_of_pos_of_pos (effGap_pos hd2 hs)
    (effGap_pos hd1 hs)

theorem rootReadout_gt_one {d1 d2 sigma : Rat}
    (hd1 : 0 < d1) (hs : 0 ≤ sigma) (h : d1 < d2) :
    1 < rootReadout d1 d2 sigma := by
  unfold rootReadout effGap
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < d1 + sigma)]
  grind

theorem rootReadout_lt_sharp_ratio {d1 d2 sigma : Rat}
    (hd1 : 0 < d1) (hs : 0 < sigma) (h : d1 < d2) :
    rootReadout d1 d2 sigma < d2 / d1 := by
  unfold rootReadout effGap
  have hd10 : d1 ≠ 0 := by grind
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < d1 + sigma)]
  have e : d2 / d1 * (d1 + sigma)
      = d2 * (d1 + sigma) / d1 := div_mul_eq hd10
  rw [e, Rat.lt_div_iff hd1]
  have hmul := Rat.mul_lt_mul_of_pos_right hs
    (show (0 : Rat) < d2 - d1 by grind)
  grind

/-- Main: the pressure ratio across two gaps is the
fourth power of the root readout, above one exactly
when the first gap is the smaller, and strictly
softened toward one against the sharp ratio at
positive width. -/
theorem gap_ratio_softening
    {k d1 d2 sigma : Rat} (hk : 0 < k) (hd1 : 0 < d1)
    (hs : 0 < sigma) (h : d1 < d2) :
    pressure k d1 sigma / pressure k d2 sigma
        = pow4 (rootReadout d1 d2 sigma)
      ∧ 1 < rootReadout d1 d2 sigma
      ∧ rootReadout d1 d2 sigma < d2 / d1
      ∧ 1 < pressure k d1 sigma / pressure k d2 sigma
      ∧ pressure k d1 sigma / pressure k d2 sigma
        < pow4 (d2 / d1)
      ∧ pressure k d2 sigma < pressure k d1 sigma := by
  have hd2 : 0 < d2 := by grind
  have hratio := pressure_ratio_eq (k := k) (sigma := sigma) (by grind) hd1 hd2
    (by grind)
  have hroot1 := rootReadout_gt_one (sigma := sigma) hd1 (by grind) h
  have hrootpos := rootReadout_pos (sigma := sigma) hd1 hd2 (by grind)
  have hsoft := rootReadout_lt_sharp_ratio hd1 hs h
  refine ⟨hratio, hroot1, hsoft, ?_, ?_,
    pressure_lt_of_gap_lt (sigma := sigma) hk hd1 (by grind) h⟩
  · rw [hratio]
    have hpow := pow4_lt_pow4 (by grind : (0 : Rat) < 1)
      hroot1
    rw [pow4_one] at hpow
    exact hpow
  · rw [hratio]
    exact pow4_lt_pow4 hrootpos hsoft

theorem recoveredSigma_spec {d1 d2 q : Rat} (hq : q ≠ 1) :
    effGap d2 (recoveredSigma d1 d2 q)
      = q * effGap d1 (recoveredSigma d1 d2 q) := by
  unfold recoveredSigma effGap
  grind

theorem rootReadout_recovered {d1 d2 q : Rat}
    (hq : q ≠ 1)
    (heff : effGap d1 (recoveredSigma d1 d2 q) ≠ 0) :
    rootReadout d1 d2 (recoveredSigma d1 d2 q) = q := by
  unfold rootReadout
  rw [recoveredSigma_spec hq]
  grind

/-- Invert a nonunit root readout using the pooled attenuation inverse. The
shift to `d1 + sigma - 1` gives the same denominator for both models. -/
private theorem width_eq_of_readout {d1 d2 sigma q : Rat} (hden : effGap d1 sigma ≠ 0)
    (hq : q ≠ 1) (hreadout : rootReadout d1 d2 sigma = q) :
    sigma = recoveredSigma d1 d2 q := by
  have den : d1 + sigma ≠ 0 := hden
  have qdiff := sub_ne_zero.mpr hq
  have cross := (div_eq_iff den).mp hreadout
  have normalized : q - 1 = (d2 - d1) / (d1 + sigma) := by
    apply (eq_div_iff den).2
    change d2 + sigma = q * (d1 + sigma) at cross
    linear_combination -cross
  have different : d2 - d1 ≠ 0 := by
    intro hzero
    rw [hzero, zero_div] at normalized
    exact qdiff normalized
  have obs : (q - 1) / (2 * (d2 - d1)) ≠ 0 :=
    div_ne_zero qdiff (mul_ne_zero (by norm_num) different)
  have matching_readout : ColdFrontMeasured.rEff 3 (d1 + sigma - 1) =
      (q - 1) / (2 * (d2 - d1)) := by
    rw [normalized]
    unfold ColdFrontMeasured.rEff ColdFrontMeasured.atten ColdFrontMeasured.bounceOf
    rw [show 1 + (d1 + sigma - 1) = d1 + sigma by ring]
    norm_num
    field_simp [den, different]
  have inverse := ColdFrontMeasured.load_recovery matching_readout obs
  rw [show ColdFrontMeasured.bounceOf 3 = 1 / 2 by norm_num [ColdFrontMeasured.bounceOf],
    show (1 : Rat) / 2 / ((q - 1) / (2 * (d2 - d1))) = (d2 - d1) / (q - 1) by
      field_simp [qdiff, different]] at inverse
  have total : d1 + sigma = (d2 - d1) / (q - 1) := by linarith only [inverse]
  have product := (eq_div_iff qdiff).mp total
  unfold recoveredSigma
  apply (eq_div_iff qdiff).2
  linear_combination product

/-- A positive reference gap and a nonunit root readout identify a unique
nonnegative width whenever the recovered width is nonnegative. -/
theorem two_gap_identification
    {d1 d2 q : Rat} (hd1 : 0 < d1) (hq : q ≠ 1) (hpos : 0 ≤ recoveredSigma d1 d2 q) :
    rootReadout d1 d2 (recoveredSigma d1 d2 q) = q
      ∧ ∀ sigma : Rat, 0 ≤ sigma →
        rootReadout d1 d2 sigma = q →
        sigma = recoveredSigma d1 d2 q := by
  refine ⟨rootReadout_recovered hq (effGap_pos hd1 hpos).ne', ?_⟩
  exact fun sigma hs hreadout => width_eq_of_readout (effGap_pos hd1 hs).ne' hq hreadout

theorem recoveredSigma_rootReadout {d1 d2 sigma : Rat}
    (hd1 : 0 < d1) (hs : 0 ≤ sigma) (h : d1 ≠ d2) :
    recoveredSigma d1 d2 (rootReadout d1 d2 sigma) = sigma := by
  have positive := effGap_pos hd1 hs
  have nonunit : rootReadout d1 d2 sigma ≠ 1 := by
    intro heq
    have cross := (div_eq_iff positive.ne').mp heq
    unfold effGap at cross
    exact h (by linarith only [cross])
  exact (width_eq_of_readout positive.ne' nonunit rfl).symm

/-- With a positive reference gap and nonunit root ratios, a common physical
width exists exactly when the recovered widths agree and are nonnegative. -/
theorem three_gap_consistency
    {d1 d2 d3 q12 q13 : Rat} (hd1 : 0 < d1)
    (hq12 : q12 ≠ 1) (hq13 : q13 ≠ 1) :
    (∃ sigma : Rat, 0 ≤ sigma
        ∧ rootReadout d1 d2 sigma = q12
        ∧ rootReadout d1 d3 sigma = q13)
      ↔ (0 ≤ recoveredSigma d1 d2 q12
        ∧ recoveredSigma d1 d2 q12
          = recoveredSigma d1 d3 q13) := by
  constructor
  · rintro ⟨sigma, hs, h12, h13⟩
    have den := (effGap_pos hd1 hs).ne'
    have rec12 := width_eq_of_readout den hq12 h12
    have rec13 := width_eq_of_readout den hq13 h13
    exact ⟨rec12 ▸ hs, rec12.symm.trans rec13⟩
  · rintro ⟨hpos, heq⟩
    have den := (effGap_pos hd1 hpos).ne'
    exact ⟨_, hpos, rootReadout_recovered hq12 den,
      heq.symm ▸ rootReadout_recovered hq13 (heq ▸ den)⟩

theorem pow4_ge_self_of_ge_one {x : Rat} (h : 1 ≤ x) :
    x ≤ pow4 x := by
  unfold pow4
  have hx : (0 : Rat) ≤ x := by grind
  have hsq : x ≤ x * x := by
    have hh := Rat.mul_le_mul_of_nonneg_left h hx
    grind
  have hcube : x * x ≤ x * x * x := by
    have hh := Rat.mul_le_mul_of_nonneg_left h
      (Rat.mul_nonneg hx hx)
    grind
  have hfour : x * x * x ≤ x * x * x * x := by
    have hh := Rat.mul_le_mul_of_nonneg_left h
      (Rat.mul_nonneg (Rat.mul_nonneg hx hx) hx)
    grind
  grind

/-- Main: pressure within tolerance iff the declared
coefficient is below tolerance times the fourth
power of the effective gap; some gap attains every
tolerance and the threshold is sharp in effective
gap. -/
theorem pressure_tolerance_threshold
    {k sigma eps : Rat} (hk : 0 < k) (hs : 0 ≤ sigma)
    (heps : 0 < eps) :
    (∀ d : Rat, 0 < d →
      (pressure k d sigma < eps
        ↔ k < eps * pow4 (effGap d sigma)))
      ∧ (∃ d : Rat, 0 < d ∧ pressure k d sigma < eps)
      ∧ ∀ d : Rat, 0 < d →
        eps * pow4 (effGap d sigma) ≤ k →
        eps ≤ pressure k d sigma := by
  have hiff : ∀ d : Rat, 0 < d →
      (pressure k d sigma < eps
        ↔ k < eps * pow4 (effGap d sigma)) := by
    intro d hd
    unfold pressure
    have hp := pow4_pos (effGap_pos hd hs)
    rw [Rat.div_lt_iff hp]
  have ratio_pos : (0 : Rat) < k / eps := div_pos_of_pos_of_pos hk heps
  refine ⟨hiff, ⟨k / eps + 1, by linarith, ?_⟩, ?_⟩
  · rw [hiff _ (by linarith)]
    have heff : k / eps + 1
        ≤ effGap (k / eps + 1) sigma := by
      unfold effGap; grind
    have hge : (1 : Rat) ≤ effGap (k / eps + 1) sigma := by
      grind
    have hpow := pow4_ge_self_of_ge_one hge
    have hlt : k / eps
        < pow4 (effGap (k / eps + 1) sigma) := by grind
    rw [Rat.div_lt_iff heps] at hlt
    grind
  · intro d hd hle
    by_cases hlt : pressure k d sigma < eps
    · rw [hiff d hd] at hlt
      grind
    · grind

theorem energy_neg {k d sigma : Rat} (hk : 0 < k)
    (hd : 0 < d) (hs : 0 ≤ sigma) :
    energy k d sigma < 0 := by
  unfold energy
  have hpos : (0 : Rat) < k / (3 * pow3 (effGap d sigma)) :=
    div_pos_of_pos_of_pos hk
      (Rat.mul_pos (by grind) (pow3_pos (effGap_pos hd hs)))
  grind

theorem energy_lt_of_gap_lt {k d1 d2 sigma : Rat}
    (hk : 0 < k) (hd1 : 0 < d1) (hs : 0 ≤ sigma)
    (h : d1 < d2) :
    energy k d1 sigma < energy k d2 sigma := by
  unfold energy effGap
  have he1 : (0 : Rat) < d1 + sigma := by grind
  have hpow := pow3_lt_pow3 he1
    (show d1 + sigma < d2 + sigma by grind)
  have hp1 : (0 : Rat) < 3 * pow3 (d1 + sigma) :=
    Rat.mul_pos (by grind) (pow3_pos he1)
  have hp2 : (0 : Rat) < 3 * pow3 (d2 + sigma) :=
    Rat.mul_pos (by grind)
      (pow3_pos (by grind : (0 : Rat) < d2 + sigma))
  have hfrac : k / (3 * pow3 (d2 + sigma))
      < k / (3 * pow3 (d1 + sigma)) :=
    div_lt_div_of_pos hk hp1 (by grind)
  grind

theorem energy_diff_eq {k a b : Rat} (ha : 0 < a)
    (hb : 0 < b) :
    -(k / (3 * pow3 b)) - (-(k / (3 * pow3 a)))
      = k * (b - a) * (b * b + b * a + a * a)
        / (3 * pow3 a * pow3 b) := by
  unfold pow3
  field_simp [ha.ne', hb.ne']; ring

/-- The energy rise over an increasing pair of positive gaps lies strictly
between the respective endpoint pressures times the gap increment. -/
theorem energy_work_bounds
    {k d1 d2 sigma : Rat} (hk : 0 < k) (hd1 : 0 < d1)
    (hs : 0 ≤ sigma) (h : d1 < d2) :
    energy k d1 sigma < 0
      ∧ energy k d1 sigma < energy k d2 sigma
      ∧ pressure k d2 sigma * (d2 - d1)
        < energy k d2 sigma - energy k d1 sigma
      ∧ energy k d2 sigma - energy k d1 sigma
        < pressure k d1 sigma * (d2 - d1) := by
  let a := effGap d1 sigma
  let b := effGap d2 sigma
  let work := k * (d2 - d1)
  let quadratic := b * b + b * a + a * a
  let denominator := 3 * a ^ 3 * b ^ 3
  have ha : 0 < a := effGap_pos hd1 hs
  have hb : 0 < b := effGap_pos (hd1.trans h) hs
  have hab : a < b := add_lt_add_left h sigma
  have hw : 0 < work := mul_pos hk (sub_pos.mpr h)
  have hd : 0 < denominator := mul_pos (mul_pos (by norm_num) (pow_pos ha _)) (pow_pos hb _)
  have quadratic_pos : 0 < quadratic := by dsimp [quadratic]; positivity
  have square_a := mul_lt_mul_of_pos_right hab ha
  have square_b := mul_lt_mul_of_pos_left hab hb
  have qa : 3 * a ^ 2 < quadratic := by dsimp [quadratic]; nlinarith only [square_a, square_b]
  have qb : quadratic < 3 * b ^ 2 := by dsimp [quadratic]; nlinarith only [square_a, square_b]
  have lower : 3 * a ^ 3 < b * quadratic := by
    nlinarith only [mul_lt_mul_of_pos_left qa ha, mul_lt_mul_of_pos_right hab quadratic_pos]
  have upper : a * quadratic < 3 * b ^ 3 := by
    nlinarith only [mul_lt_mul_of_pos_left qb hb, mul_lt_mul_of_pos_right hab quadratic_pos]
  have energy_change : energy k d2 sigma - energy k d1 sigma = work * quadratic / denominator := by
    unfold energy
    rw [energy_diff_eq ha hb]
    have difference : b - a = d2 - d1 := by dsimp [a, b, effGap]; ring
    change k * (b - a) * quadratic / denominator = _
    rw [difference]
  refine ⟨energy_neg hk hd1 hs, energy_lt_of_gap_lt hk hd1 hs h, ?_, ?_⟩
  · rw [energy_change]
    change k / b ^ 4 * (d2 - d1) < work * quadratic / denominator
    apply (lt_div_iff₀ hd).2
    calc
      _ = work * (3 * a ^ 3) / b := by dsimp [work, denominator]; field_simp [hb.ne']
      _ < work * quadratic := (div_lt_iff₀ hb).2 <| by
        nlinarith only [mul_lt_mul_of_pos_left lower hw]
  · rw [energy_change]
    change work * quadratic / denominator < k / a ^ 4 * (d2 - d1)
    apply (div_lt_iff₀ hd).2
    calc
      _ < work * (3 * b ^ 3) / a := (lt_div_iff₀ ha).2 <| by
        nlinarith only [mul_lt_mul_of_pos_left upper hw]
      _ = _ := by dsimp [work, denominator]; field_simp [ha.ne']

end

end LeanPool.CasimirInterfaceGap
