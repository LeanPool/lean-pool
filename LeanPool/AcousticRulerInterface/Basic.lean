/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import Mathlib.Algebra.Order.Field.Rat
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

theorem bernoulli {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    1 + n * x ≤ powR (1 + x) n :=
  one_add_mul_le_pow ((by decide : (-2 : Rat) ≤ 0).trans hx) n

theorem powR_inv {r : Rat} (_hr0 : 0 < r) (n : Nat) :
    powR (1 / r) n = 1 / powR r n := by
  simp only [powR, one_div, inv_pow]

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
  · exact ⟨1, by rw [hr]; grind⟩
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
  exact div_pos_of_pos_of_pos (by grind) hd

theorem angle_nonneg {r sigma d : Rat} (hr : 0 ≤ r) (hs : 0 ≤ sigma) (hd : 0 < d) :
    0 ≤ angle r sigma d := by
  unfold angle
  exact div_nonneg_of_nonneg_of_pos (by grind) hd

theorem sharpAngle_pos {r d : Rat} (hr : 0 < r) (hd : 0 < d) :
    0 < sharpAngle r d := by
  unfold sharpAngle
  exact div_pos_of_pos_of_pos hr hd

theorem angle_gt_sharp {r sigma d : Rat} (hs : 0 < sigma) (hd : 0 < d) :
    sharpAngle r d < angle r sigma d := by
  unfold sharpAngle angle
  apply (div_lt_div_of_pos hd hd).mpr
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
  apply (div_lt_div_of_pos (by grind) h1).mpr
  have hp := Rat.mul_lt_mul_of_pos_left h (show (0 : Rat) < r + sigma by grind)
  grind

theorem angle_mono_width {r s1 s2 d : Rat} (hd : 0 < d) (h : s1 < s2) :
    angle r s1 d < angle r s2 d := by
  unfold angle
  apply (div_lt_div_of_pos hd hd).mpr
  exact Rat.mul_lt_mul_of_pos_right (by grind) hd

theorem angle_mono_ruler {r1 r2 sigma d : Rat} (hd : 0 < d) (h : r1 < r2) :
    angle r1 sigma d < angle r2 sigma d := by
  unfold angle
  apply (div_lt_div_of_pos hd hd).mpr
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

theorem angle_ratio_dist {r sigma d1 d2 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1) (h2 : 0
    < d2) :
    angle r sigma d1 / angle r sigma d2 = d2 / d1 := by
  unfold angle
  have e1 : d1 ≠ 0 := by grind
  have e2 : d2 ≠ 0 := by grind
  have e3 : r + sigma ≠ 0 := by grind
  grind

theorem angle_product_eq {r sigma d1 d2 : Rat} (h1 : 0 < d1) (h2 : 0 < d2) :
    angle r sigma d1 * d1 = angle r sigma d2 * d2 := by
  rw [angle_mul_dist h1, angle_mul_dist h2]

theorem angle_closure {r sigma d1 d2 d3 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1) (h2 : 0
    < d2) (h3 : 0 < d3) :
    (angle r sigma d1 / angle r sigma d2) * (angle r sigma d2 / angle r sigma d3) * (angle r sigma
      d3 / angle r sigma d1) = 1 := by
  rw [angle_ratio_dist hr hs h1 h2, angle_ratio_dist hr hs h2 h3,
    angle_ratio_dist hr hs h3 h1]
  have e1 : d1 ≠ 0 := by grind
  have e2 : d2 ≠ 0 := by grind
  have e3 : d3 ≠ 0 := by grind
  grind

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
  exact div_pos_of_pos_of_pos (Rat.mul_pos hr hd) (by grind)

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
  exact div_pos_of_pos_of_pos hs (by grind)

theorem bias_lt_one {r sigma : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) :
    biasFrac r sigma < 1 := by
  unfold biasFrac
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < r + sigma)]; grind

theorem bias_mono_width {r s1 s2 : Rat} (hr : 0 < r) (h1 : 0 ≤ s1) (h : s1 < s2) :
    biasFrac r s1 < biasFrac r s2 := by
  unfold biasFrac
  apply (div_lt_div_of_pos (by grind) (by grind)).mpr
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

theorem angle_width_eq_ruler {r d : Rat} (_hr : 0 < r) (hd : 0 < d) :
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
/-- Main: ordering exact: farther smaller, wider larger, larger ruler larger; equal angles force
equal width or distance. -/
theorem angle_ordering {r r2 s1 s2 d d2 : Rat} (hr : 0 < r) (hs1 : 0 ≤ s1) (hd : 0 < d) (hruler : r
    < r2) (hwidth : s1 < s2) (hdist : d < d2) :
    angle r s1 d2 < angle r s1 d ∧ angle r s1 d < angle r s2 d ∧ angle r s1 d < angle r2 s1 d ∧
      (angle r s1 d = angle r s2 d ↔ s1 = s2) ∧ (angle r s1 d = angle r s1 d2 ↔ d = d2) := by
  exact ⟨angle_anti_dist hr hs1 hd hdist, angle_mono_width hd hwidth,
    angle_mono_ruler hd hruler, angle_eq_iff_width hd,
    angle_eq_iff_dist hr hs1 hd (by grind)⟩
/-- Main: two-distance angle ratio is the inverse distance ratio; width cancels in the ratio but
not the product. -/
theorem two_distance_ratio {r sigma d1 d2 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1) (h2 :
    0 < d2) :
    angle r sigma d1 / angle r sigma d2 = d2 / d1 ∧ angle r sigma d1 * d1 = angle r sigma d2 * d2 ∧
      angle r sigma d1 * d1 = r + sigma := by
  exact ⟨angle_ratio_dist hr hs h1 h2, angle_product_eq h1 h2,
    angle_mul_dist h1⟩
/-- Main: three-distance angle ratios close to one around any loop. -/
theorem three_distance_closure {r sigma d1 d2 d3 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1)
    (h2 : 0 < d2) (h3 : 0 < d3) :
    (angle r sigma d1 / angle r sigma d2) * (angle r sigma d2 / angle r sigma d3) * (angle r sigma
      d3 / angle r sigma d1) = 1 ∧ angle r sigma d1 / angle r sigma d3 = d3 / d1 := by
  exact ⟨angle_closure hr hs h1 h2 h3, angle_ratio_dist hr hs h1 h3⟩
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
