/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

import LeanPool.ScaleBridge.ThreeFront
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Intervals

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

/-! ## Square helpers -/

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
  · rw [he]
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

theorem msd_pos {a sigma t : Rat} (ha : 0 < a) (ht : 0 < t) : 0 < msd a sigma t := by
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

/-- Squaring is injective on nonnegative rational numbers. -/
theorem rat_mul_self_injective_nonneg {a b : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a = b * b) : a = b := by
  by_cases h : a < b
  · have := sq_lt_sq ha h
    grind
  · by_cases h' : b < a
    · have := sq_lt_sq hb h'
      grind
    · grind

theorem msd_eq_width {a s1 s2 t : Rat} (h1 : 0 ≤ s1)
    (h2 : 0 ≤ s2) (h : msd a s1 t = msd a s2 t) : s1 = s2 := by
  apply rat_mul_self_injective_nonneg h1 h2
  unfold msd at h
  grind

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

theorem msd_double_at_frac_one {a sigma : Rat} (ha : 0 < a) :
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

/-- Use the pooled affine load model with time in place of width. -/
private theorem affine_readout_eq (a sigma t : Rat) :
    ScaleBridge.loadModel a (sigma * sigma) t = msd a sigma t := by
  unfold ScaleBridge.loadModel msd
  exact Rat.add_comm _ _

theorem slope_msd {a sigma t1 t2 : Rat} (h : t1 < t2) :
    slope (msd a sigma t1) (msd a sigma t2) t1 t2 = a :=
  (ScaleBridge.slope_forced (ne_of_lt h) (affine_readout_eq a sigma t1)
    (affine_readout_eq a sigma t2)).1.symm

theorem intercept_msd {a sigma t1 t2 : Rat} (h : t1 < t2) :
    intercept (msd a sigma t1) (msd a sigma t2) t1 t2 = sigma * sigma := by
  have pooled := (ScaleBridge.slope_forced (ne_of_lt h) (affine_readout_eq a sigma t1)
    (affine_readout_eq a sigma t2)).2.symm
  refine Eq.trans ?_ pooled
  unfold intercept ScaleBridge.interceptOf ScaleBridge.slopeOf
  have hne : t2 - t1 ≠ 0 := by grind
  field_simp [hne]
  ring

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
    (h1 : 0 < t1) (h : t1 < t2) :
    1 < msd a sigma t2 / msd a sigma t1 := by
  have hm1 : 0 < msd a sigma t1 := msd_pos ha h1
  rw [Rat.lt_div_iff hm1]
  have := msd_mono_time (sigma := sigma) ha h
  grind

theorem ratio_lt_sharp_ratio {a sigma t1 t2 : Rat}
    (ha : 0 < a) (hs : 0 < sigma) (h1 : 0 < t1)
    (h : t1 < t2) :
    msd a sigma t2 / msd a sigma t1 < t2 / t1 := by
  have hm1 : 0 < msd a sigma t1 :=
    msd_pos ha h1
  have hsq : 0 < sigma * sigma := sq_pos_of_pos hs
  have hkey : sigma * sigma * t1 < sigma * sigma * t2 :=
    Rat.mul_lt_mul_of_pos_left h hsq
  rw [div_lt_div_of_pos hm1 h1]
  unfold msd; grind

theorem ratio_closure {a sigma t1 t2 t3 : Rat} (ha : 0 < a)
    (h1 : 0 < t1) (h2 : 0 < t2)
    (h3 : 0 < t3) :
    (msd a sigma t2 / msd a sigma t1)
        * (msd a sigma t3 / msd a sigma t2)
        * (msd a sigma t1 / msd a sigma t3) = 1 := by
  have hm1 : msd a sigma t1 ≠ 0 := by
    exact Rat.ne_of_gt (msd_pos (sigma := sigma) ha h1)
  have hm2 : msd a sigma t2 ≠ 0 := by
    exact Rat.ne_of_gt (msd_pos (sigma := sigma) ha h2)
  have hm3 : msd a sigma t3 ≠ 0 := by
    exact Rat.ne_of_gt (msd_pos (sigma := sigma) ha h3)
  grind

theorem diff_ratio {a sigma t1 t2 t3 : Rat} (ha : 0 < a)
    (h1 : t1 < t2) :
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
  | zero => simp [walk_zero]
  | succ n ih =>
    rw [walk_succ, ih, Nat.cast_succ]
    ring

theorem walkSum_zero (a sigma h : Rat) :
    walkSum a sigma h 0 = 0 := rfl

theorem walkSum_succ (a sigma h : Rat) (n : Nat) :
    walkSum a sigma h (n + 1)
      = walkSum a sigma h n + walk a sigma h n := rfl

open scoped BigOperators in
private theorem walkSum_eq_sum_range (a sigma h : Rat) (n : Nat) :
    walkSum a sigma h n = ∑ k ∈ Finset.range n, walk a sigma h k := by
  induction n with
  | zero => simp [walkSum_zero]
  | succ n ih => rw [walkSum_succ, Finset.sum_range_succ, ih]

open scoped BigOperators in
theorem walkSum_closed (a sigma h : Rat) (n : Nat) :
    2 * walkSum a sigma h n
      = 2 * (n : Rat) * (sigma * sigma)
        + a * h * (n : Rat) * ((n : Rat) - 1) := by
  rw [walkSum_eq_sum_range]
  simp_rw [walk_closed, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_mul]
  have hsum := Finset.sum_range_natCast_mul_two (R := Rat) n
  nlinarith only [congrArg (fun x : Rat => a * h * x) hsum]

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

theorem walkSum_sharp_lt {a sigma h : Rat} (hs : 0 < sigma) {n : Nat} (hn : 0 < n) :
    walkSum a 0 h n < walkSum a sigma h n := by
  have offset := walkSum_excess a sigma h n
  have positive := Rat.mul_pos (Rat.natCast_pos.mpr hn) (sq_pos_of_pos hs)
  grind

/-- Main: intercept_exact. -/
theorem intercept_exact {a sigma t : Rat} (ha : 0 < a) (hs : 0 < sigma) :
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
    msd_double_at_frac_one ha,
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
  exact ⟨ratio_gt_one ha h1 h12,
    ratio_lt_sharp_ratio ha hs h1 h12,
    ratio_closure ha h1 (by grind) (by grind),
    diff_ratio ha h12,
    slope_const_pair h12 h23,
    intercept_const_pair h12 h23⟩

/-- Main: width_identification. -/
theorem width_identification {a sigma t1 t2 : Rat} (h1 : 0 < t1) (h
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
theorem readout_threshold {a sigma t Y : Rat} (ha : 0 < a) :
    (msd a sigma t < Y ↔ sigma * sigma < Y - a * t) ∧
      (msd a sigma t = Y ↔ sigma * sigma = Y - a * t) ∧
      (Y < msd a sigma t ↔ Y - a * t < sigma * sigma) ∧
      (msd a sigma t < Y ↔ t < critTime a sigma Y) := by
  exact ⟨by unfold msd; constructor <;> intro h <;> grind,
    by unfold msd; constructor <;> intro h <;> grind,
    by unfold msd; constructor <;> intro h <;> grind,
    msd_lt_iff_time_lt_crit ha⟩

/-- Main: accumulation_exact. -/
theorem accumulation_exact {a sigma h : Rat} (hs : 0 < sigma) :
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
    fun _ hn => walkSum_sharp_lt hs hn⟩

end

end DiffusionWidthInterface

end LeanPool
