/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Acoustic ruler interface

The model reads the angle as ruler length divided by distance.
The observed acoustic peak motivates using a standard ruler.
The candidate model adds width to the ruler length before taking the ratio.
At a known distance, one absolute angle determines the effective ruler.
Recovering width uses a known ruler length, and recovering ruler length uses
a known width. Recovering distance uses the known effective ruler.
-/

namespace LeanPool.AcousticRulerInterface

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

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

/-! ## Rational absolute value and powers -/

/-- Standard rational absolute value in the original notation. -/
abbrev absR (a : Rat) : Rat := |a|

theorem absR_of_nonneg {a : Rat} (h : 0 ≤ a) :
    absR a = a := abs_of_nonneg h

theorem absR_of_nonpos {a : Rat} (h : a ≤ 0) :
    absR a = -a := abs_of_nonpos h

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := abs_nonneg a

theorem le_absR (a : Rat) : a ≤ absR a := le_abs_self a

theorem neg_le_absR (a : Rat) : -a ≤ absR a := neg_le_abs a

theorem absR_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < absR a := abs_pos.mpr h

theorem absR_eq_zero {a : Rat} : absR a = 0 ↔ a = 0 := abs_eq_zero

theorem absR_neg (x : Rat) : absR (-x) = absR x := abs_neg x

theorem absR_mul (a b : Rat) :
    absR (a * b) = absR a * absR b := abs_mul a b

/-- Standard rational exponentiation in the original notation. -/
abbrev powR (a : Rat) (n : Nat) : Rat := a ^ n

theorem powR_zero (a : Rat) : powR a 0 = 1 := pow_zero a

theorem powR_succ (a : Rat) (n : Nat) :
    powR a (n + 1) = a * powR a n := pow_succ' a n

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) :
    0 ≤ powR a n := pow_nonneg ha n

theorem powR_pos {a : Rat} (ha : 0 < a) (n : Nat) :
    0 < powR a n := pow_pos ha n

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) : powR a n ≤ 1 := pow_le_one₀ (n := n) ha0 ha1

theorem powR_eq_zero_iff {a : Rat} {n : Nat} (hn : 0 < n) :
    powR a n = 0 ↔ a = 0 := pow_eq_zero_iff (Nat.ne_of_gt hn)

theorem absR_powR (a : Rat) (n : Nat) :
    absR (powR a n) = powR (absR a) n := abs_pow a n

theorem powR_add (a : Rat) (m n : Nat) :
    powR a (m + n) = powR a m * powR a n := pow_add a m n

theorem powR_le_of_le_add {a : Rat} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (m n : Nat) : powR a (m + n) ≤ powR a m :=
  pow_le_pow_of_le_one ha0 ha1 (Nat.le_add_right m n)

/-! ## The candidate ruler -/

/-- Effective ruler: sharp acoustic ruler plus the
interface width sigma. -/
@[expose] def effRuler (r sigma : Rat) : Rat := r + sigma

/-- Apparent acoustic angle at declared distance:
effective ruler over distance, the known standard
ruler relation with the candidate width added. -/
@[expose] def angle (r sigma d : Rat) : Rat :=
  (r + sigma) / d

/-- Sharp acoustic angle with no interface width. -/
@[expose] def sharpAngle (r d : Rat) : Rat := r / d

/-- Distance inferred by an observer who assumes
the sharp ruler: sharp ruler over apparent angle. -/
@[expose] def inferredDist (r sigma d : Rat) : Rat :=
  r * d / (r + sigma)

/-- Fractional distance bias from ignoring width. -/
@[expose] def biasFrac (r sigma : Rat) : Rat :=
  sigma / (r + sigma)

/-- Width recovered from an angle readout at known
sharp ruler and distance. -/
@[expose] def recoveredWidth (r d theta : Rat) : Rat :=
  theta * d - r

/-- Distance recovered from an angle readout at
known sharp ruler and width. -/
@[expose] def recoveredDist (r sigma theta : Rat) : Rat :=
  (r + sigma) / theta

/-- Sharp ruler recovered from an angle readout at
known width and distance. -/
@[expose] def recoveredRuler (sigma d theta : Rat) : Rat :=
  theta * d - sigma

theorem effRuler_pos {r sigma : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) :
    0 < effRuler r sigma := by
  unfold effRuler; grind

theorem effRuler_gt {r sigma : Rat} (hs : 0 < sigma) :
    r < effRuler r sigma := by
  unfold effRuler; grind

theorem effRuler_ge {r sigma : Rat} (hs : 0 ≤ sigma) :
    r ≤ effRuler r sigma := by
  unfold effRuler; grind

theorem effRuler_eq_iff {r sigma : Rat} :
    effRuler r sigma = r ↔ sigma = 0 := by
  unfold effRuler; grind

theorem angle_pos {r sigma d : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (hd : 0 < d) :
    0 < angle r sigma d := by
  unfold angle
  exact div_pos (by grind) hd

theorem angle_nonneg {r sigma d : Rat} (hr : 0 ≤ r) (hs : 0 ≤ sigma) (hd : 0 < d) :
    0 ≤ angle r sigma d := by
  unfold angle
  exact div_nonneg (by grind) hd.le

theorem sharpAngle_pos {r d : Rat} (hr : 0 < r) (hd : 0 < d) :
    0 < sharpAngle r d := by
  unfold sharpAngle
  exact div_pos hr hd

theorem angle_gt_sharp {r sigma d : Rat} (hs : 0 < sigma) (hd : 0 < d) :
    sharpAngle r d < angle r sigma d := by
  unfold sharpAngle angle
  apply (div_lt_div_iff₀ hd hd).mpr
  exact Rat.mul_lt_mul_of_pos_right (by grind) hd

theorem angle_ge_sharp {r sigma d : Rat} (hs : 0 ≤ sigma) (hd : 0 < d) :
    sharpAngle r d ≤ angle r sigma d := by
  by_cases h : sigma = 0
  · rw [h]
    have e : sharpAngle r d = angle r 0 d := by
      unfold sharpAngle angle; grind
    rw [e]
  · have := angle_gt_sharp (r := r) (sigma := sigma) (by grind) hd
    grind

theorem angle_eq_sharp_iff {r sigma d : Rat} (hd : 0 < d) :
    angle r sigma d = sharpAngle r d ↔ sigma = 0 := by
  unfold angle sharpAngle
  constructor
  · intro h
    have hne : d ≠ 0 := by grind
    have h2 : r + sigma = r := by
      have := congrArg (fun x => x * d) h
      rw [Rat.div_mul_cancel hne, Rat.div_mul_cancel hne] at this
      exact this
    grind
  · intro h; rw [h]; grind

theorem angle_excess {r sigma d : Rat} (hd : 0 < d) :
    angle r sigma d - sharpAngle r d = sigma / d := by
  unfold angle sharpAngle
  have hne : d ≠ 0 := by grind
  grind

theorem angle_frac_excess {r sigma d : Rat} (hr : 0 < r) (hd : 0 < d) :
    (angle r sigma d - sharpAngle r d) / sharpAngle r d = sigma / r := by
  rw [angle_excess hd]
  unfold sharpAngle
  have h1 : d ≠ 0 := by grind
  have h2 : r ≠ 0 := by grind
  grind

theorem angle_anti_dist {r sigma d1 d2 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1) (h : d1 <
    d2) :
    angle r sigma d2 < angle r sigma d1 := by
  unfold angle
  apply (div_lt_div_iff₀ (by grind) h1).mpr
  have hp := Rat.mul_lt_mul_of_pos_left h (show (0 : Rat) < r + sigma by grind)
  grind

theorem angle_mono_width {r s1 s2 d : Rat} (hd : 0 < d) (h : s1 < s2) :
    angle r s1 d < angle r s2 d := by
  unfold angle
  apply (div_lt_div_iff₀ hd hd).mpr
  exact Rat.mul_lt_mul_of_pos_right (by grind) hd

theorem angle_mono_ruler {r1 r2 sigma d : Rat} (hd : 0 < d) (h : r1 < r2) :
    angle r1 sigma d < angle r2 sigma d := by
  unfold angle
  apply (div_lt_div_iff₀ hd hd).mpr
  exact Rat.mul_lt_mul_of_pos_right (by grind) hd

theorem angle_eq_iff_width {r s1 s2 d : Rat} (hd : 0 < d) :
    angle r s1 d = angle r s2 d ↔ s1 = s2 := by
  unfold angle
  constructor
  · intro h
    have hne : d ≠ 0 := by grind
    have h2 : r + s1 = r + s2 := by
      have := congrArg (fun x => x * d) h
      rw [Rat.div_mul_cancel hne, Rat.div_mul_cancel hne] at this
      exact this
    grind
  · intro h; rw [h]

theorem angle_eq_iff_dist {r sigma d1 d2 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1) (h2 : 0
    < d2) :
    angle r sigma d1 = angle r sigma d2 ↔ d1 = d2 := by
  constructor
  · intro h
    by_cases he : d1 = d2
    · exact he
    · by_cases hlt : d1 < d2
      · have := angle_anti_dist hr hs h1 hlt; grind
      · have := angle_anti_dist hr hs h2 (show d2 < d1 by grind); grind
  · intro h; rw [h]

theorem angle_mul_dist {r sigma d : Rat} (hd : 0 < d) :
    angle r sigma d * d = r + sigma := by
  unfold angle
  exact Rat.div_mul_cancel (by grind)

theorem angle_ratio_dist {r sigma d1 d2 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) :
    angle r sigma d1 / angle r sigma d2 = d2 / d1 := by
  exact div_div_div_cancel_left₀ d1 d2 (add_pos_of_pos_of_nonneg hr hs).ne'

theorem angle_product_eq {r sigma d1 d2 : Rat} (h1 : 0 < d1) (h2 : 0 < d2) :
    angle r sigma d1 * d1 = angle r sigma d2 * d2 := by
  rw [angle_mul_dist h1, angle_mul_dist h2]

theorem angle_closure {r sigma d1 d2 d3 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1) (h2 : 0
    < d2) (h3 : 0 < d3) :
    (angle r sigma d1 / angle r sigma d2) * (angle r sigma d2 / angle r sigma d3) * (angle r sigma
      d3 / angle r sigma d1) = 1 := by
  have angle1 := (angle_pos hr hs h1).ne'
  have angle2 := (angle_pos hr hs h2).ne'
  have angle3 := (angle_pos hr hs h3).ne'
  rw [div_mul_div_cancel₀ angle2, div_mul_div_cancel₀ angle3, div_self angle1]

theorem recoveredWidth_angle {r sigma d : Rat} (hd : 0 < d) :
    recoveredWidth r d (angle r sigma d) = sigma := by
  unfold recoveredWidth
  rw [angle_mul_dist hd]; grind

theorem angle_recoveredWidth {r d theta : Rat} (hd : 0 < d) :
    angle r (recoveredWidth r d theta) d = theta := by
  unfold angle recoveredWidth
  have hne : d ≠ 0 := by grind
  grind

theorem recoveredDist_angle {r sigma d : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (hd : 0 < d) :
    recoveredDist r sigma (angle r sigma d) = d := by
  unfold recoveredDist angle
  have e1 : d ≠ 0 := by grind
  have e2 : r + sigma ≠ 0 := by grind
  have e3 : (r + sigma) / d ≠ 0 := by grind
  grind

theorem angle_recoveredDist {r sigma theta : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (ht : 0 < theta) :
    angle r sigma (recoveredDist r sigma theta) = theta := by
  unfold angle recoveredDist
  have hne : theta ≠ 0 := by grind
  have e2 : r + sigma ≠ 0 := by grind
  have e3 : (r + sigma) / theta ≠ 0 := by grind
  grind

theorem recoveredRuler_angle {r sigma d : Rat} (hd : 0 < d) :
    recoveredRuler sigma d (angle r sigma d) = r := by
  unfold recoveredRuler
  rw [angle_mul_dist hd]; grind

theorem angle_recoveredRuler {sigma d theta : Rat} (hd : 0 < d) :
    angle (recoveredRuler sigma d theta) sigma d = theta := by
  unfold angle recoveredRuler
  have hne : d ≠ 0 := by grind
  grind

theorem inferredDist_pos {r sigma d : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (hd : 0 < d) :
    0 < inferredDist r sigma d := by
  unfold inferredDist
  exact div_pos (Rat.mul_pos hr hd) (by grind)

theorem inferredDist_lt {r sigma d : Rat} (hr : 0 < r) (hs : 0 < sigma) (hd : 0 < d) :
    inferredDist r sigma d < d := by
  unfold inferredDist
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < r + sigma)]
  have hp := Rat.mul_lt_mul_of_pos_right (show r < r + sigma by grind) hd
  grind

theorem inferredDist_le {r sigma d : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (hd : 0 < d) :
    inferredDist r sigma d ≤ d := by
  by_cases h : sigma = 0
  · rw [h]; unfold inferredDist; grind
  · have := inferredDist_lt (sigma := sigma) hr (by grind) hd; grind

theorem inferredDist_frac {r sigma d : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (hd : 0 < d) :
    inferredDist r sigma d / d = r / (r + sigma) := by
  unfold inferredDist
  have e1 : d ≠ 0 := by grind
  have e2 : r + sigma ≠ 0 := by grind
  grind

theorem bias_eq {r sigma d : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (hd : 0 < d) :
    1 - inferredDist r sigma d / d = biasFrac r sigma := by
  rw [inferredDist_frac hr hs hd]
  unfold biasFrac
  have hne : r + sigma ≠ 0 := by grind
  grind

theorem bias_pos {r sigma : Rat} (hr : 0 < r) (hs : 0 < sigma) :
    0 < biasFrac r sigma := by
  unfold biasFrac
  exact div_pos hs (by grind)

theorem bias_lt_one {r sigma : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) :
    biasFrac r sigma < 1 := by
  unfold biasFrac
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < r + sigma)]; grind

theorem bias_mono_width {r s1 s2 : Rat} (hr : 0 < r) (h1 : 0 ≤ s1) (h : s1 < s2) :
    biasFrac r s1 < biasFrac r s2 := by
  unfold biasFrac
  apply (div_lt_div_iff₀ (by grind) (by grind)).mpr
  have hp := Rat.mul_lt_mul_of_pos_right h hr
  grind

theorem bias_half {r : Rat} (hr : 0 < r) :
    biasFrac r r = 1 / 2 := by
  unfold biasFrac
  have hne : r + r ≠ 0 := by grind
  grind

theorem angle_scaling {r sigma d t : Rat} (ht : 0 < t) :
    angle (t * r) (t * sigma) (t * d) = angle r sigma d := by
  unfold angle
  have hne : t ≠ 0 := by grind
  grind

theorem angle_trade {r sigma d : Rat} :
    angle r sigma d = angle (r + sigma) 0 d := by
  unfold angle; grind

theorem angle_width_eq_ruler {r d : Rat} (hd : 0 < d) :
    angle r r d = 2 * sharpAngle r d := by
  unfold angle sharpAngle
  have hne : d ≠ 0 := by grind
  grind

theorem angle_zero_width {r d : Rat} :
    angle r 0 d = sharpAngle r d := by
  unfold angle sharpAngle; grind

theorem sharp_mul_dist {r d : Rat} (hd : 0 < d) :
    sharpAngle r d * d = r := by
  unfold sharpAngle
  exact Rat.div_mul_cancel (by grind)

/-- Main: width shifts the ruler; apparent angle exceeds sharp by sigma over distance, fractional
excess sigma over ruler. -/
theorem ruler_shift {r sigma d : Rat} (hr : 0 < r) (hs : 0 < sigma) (hd : 0 < d) :
    r < effRuler r sigma ∧ sharpAngle r d < angle r sigma d ∧ angle r sigma d - sharpAngle r d =
      sigma / d ∧ (angle r sigma d - sharpAngle r d) / sharpAngle r d = sigma / r ∧ 0 < angle r
      sigma d := by
  exact ⟨effRuler_gt hs, angle_gt_sharp hs hd, angle_excess hd,
    angle_frac_excess hr hd, angle_pos hr (by grind) hd⟩
/-- Each angle comparison uses only the conditions on the inputs it compares. -/
theorem angle_ordering {r r2 s1 s2 d d2 : Rat} (hd : 0 < d) :
    (0 < r → 0 ≤ s1 → d < d2 → angle r s1 d2 < angle r s1 d) ∧
      (s1 < s2 → angle r s1 d < angle r s2 d) ∧
      (r < r2 → angle r s1 d < angle r2 s1 d) ∧
      (angle r s1 d = angle r s2 d ↔ s1 = s2) ∧
      (0 < r → 0 ≤ s1 → 0 < d2 → (angle r s1 d = angle r s1 d2 ↔ d = d2)) := by
  exact ⟨fun hr hs h => angle_anti_dist hr hs hd h, angle_mono_width hd,
    angle_mono_ruler hd, angle_eq_iff_width hd, fun hr hs => angle_eq_iff_dist hr hs hd⟩

/-- Main: two-distance angle ratio is the inverse distance ratio; width cancels in the ratio but
not the product. -/
theorem two_distance_ratio {r sigma d1 d2 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1) (h2 :
    0 < d2) :
    angle r sigma d1 / angle r sigma d2 = d2 / d1 ∧ angle r sigma d1 * d1 = angle r sigma d2 * d2 ∧
      angle r sigma d1 * d1 = r + sigma := by
  exact ⟨angle_ratio_dist hr hs, angle_product_eq h1 h2,
    angle_mul_dist h1⟩
/-- Main: three-distance angle ratios close to one around any loop. -/
theorem three_distance_closure {r sigma d1 d2 d3 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1)
    (h2 : 0 < d2) (h3 : 0 < d3) :
    (angle r sigma d1 / angle r sigma d2) * (angle r sigma d2 / angle r sigma d3) * (angle r sigma
      d3 / angle r sigma d1) = 1 ∧ angle r sigma d1 / angle r sigma d3 = d3 / d1 := by
  exact ⟨angle_closure hr hs h1 h2 h3, angle_ratio_dist hr hs⟩
/-- Invert one absolute angle given the other model inputs. At fixed ruler length
and distance, equal angles give equal widths. -/
theorem width_identification {r sigma d theta : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (hd : 0 < d) :
    recoveredWidth r d (angle r sigma d) = sigma ∧ angle r (recoveredWidth r d theta) d = theta ∧
      recoveredDist r sigma (angle r sigma d) = d ∧ recoveredRuler sigma d (angle r sigma d) = r ∧
      (∀ s : Rat, angle r s d = angle r sigma d → s = sigma) := by
  refine ⟨recoveredWidth_angle hd, angle_recoveredWidth hd,
    recoveredDist_angle hr hs hd, recoveredRuler_angle hd, ?_⟩
  intro s h
  exact (angle_eq_iff_width hd).mp h
/-- Main: ignoring width underestimates distance by exactly the bias fraction sigma over ruler plus
sigma. -/
theorem distance_bias {r sigma d : Rat} (hr : 0 < r) (hs : 0 < sigma) (hd : 0 < d) :
    inferredDist r sigma d < d ∧ inferredDist r sigma d / d = r / (r + sigma) ∧ 1 - inferredDist r
      sigma d / d = biasFrac r sigma ∧ 0 < biasFrac r sigma ∧ biasFrac r sigma < 1 := by
  exact ⟨inferredDist_lt hr hs hd, inferredDist_frac hr (by grind) hd,
    bias_eq hr (by grind) hd, bias_pos hr hs, bias_lt_one hr (by grind)⟩

end

end LeanPool.AcousticRulerInterface
