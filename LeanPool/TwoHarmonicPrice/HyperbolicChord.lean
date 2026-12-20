/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise hyperbolic inequality for C201 Appendix B

The chord is used in Appendix B of C201, *Paid calibration*.

The second-variation gap factors into a square with a nonnegative coefficient.
Its sign follows by comparing twice a secant slope of `cosh ∘ sqrt`
with the hyperbolic sinc at one of the endpoint radii.
-/

@[expose] public section

noncomputable section

namespace C201.AppendixB

open Real Set

@[simp]
theorem sinhc_zero : sinhc 0 = 1 := by simp [sinhc, dslope_same, Real.deriv_sinh]

theorem sinhc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : sinhc x = Real.sinh x / x := by
  rw [sinhc, dslope_of_ne _ hx, slope_def_field, sub_zero, Real.sinh_zero, sub_zero]

theorem mul_sinhc (x : ℝ) : x * sinhc x = Real.sinh x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [sinhc_of_ne_zero hx]
  field_simp

@[simp]
theorem sinhc_neg (x : ℝ) : sinhc (-x) = sinhc x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [sinhc_of_ne_zero (neg_ne_zero.mpr hx), sinhc_of_ne_zero hx, Real.sinh_neg,
    neg_div_neg_eq]

@[simp]
theorem sinhc_abs (x : ℝ) : sinhc |x| = sinhc x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, sinhc_neg]

theorem analyticAt_sinhc (x : ℝ) : AnalyticAt ℝ sinhc x :=
  Real.analyticAt_sinh.dslope 0

theorem continuous_sinhc : Continuous sinhc :=
  continuous_iff_continuousAt.mpr fun x => (analyticAt_sinhc x).continuousAt

theorem mul_deriv_sinhc (x : ℝ) : x * deriv sinhc x = Real.cosh x - sinhc x := by
  have h := (hasDerivAt_id x).mul (analyticAt_sinhc x).differentiableAt.hasDerivAt
  have hs : id * sinhc = Real.sinh := funext mul_sinhc
  have he := h.deriv
  rw [hs, Real.deriv_sinh] at he
  simp only [id_eq, one_mul] at he
  linarith

theorem deriv_sinhc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv sinhc x = (x * Real.cosh x - Real.sinh x) / x ^ 2 := by
  apply (eq_div_iff (pow_ne_zero 2 hx)).2
  calc
    deriv sinhc x * x ^ 2 = x * (x * deriv sinhc x) := by ring
    _ = x * Real.cosh x - Real.sinh x := by rw [mul_deriv_sinhc, mul_sub, mul_sinhc]

@[simp]
theorem deriv_sinhc_zero : deriv sinhc 0 = 0 := by
  have h := (analyticAt_sinhc (-(0 : ℝ))).differentiableAt.hasDerivAt
  have hinner : HasDerivAt (fun x : ℝ => -x) (-1) (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).neg
  have hn : HasDerivAt (fun x : ℝ => sinhc (-x)) (deriv sinhc 0 * -1) 0 := by
    simpa only [neg_zero, Function.comp_def] using h.comp (0 : ℝ) hinner
  rw [show (fun x : ℝ => sinhc (-x)) = sinhc from funext sinhc_neg] at hn
  linarith [hn.deriv]

theorem sinhc_le_cosh (x : ℝ) : sinhc x ≤ Real.cosh x := by
  have hx : 0 ≤ |x| := abs_nonneg x
  rcases hx.eq_or_lt with hxz | hxp
  · rw [← sinhc_abs x, ← Real.cosh_abs (x := x), ← hxz, sinhc_zero, Real.cosh_zero]
  obtain ⟨t, ht, h⟩ :=
    exists_hasDerivAt_eq_slope Real.sinh Real.cosh hxp Real.continuous_sinh.continuousOn
      (fun t _ => Real.hasDerivAt_sinh t)
  rw [Real.sinh_zero, sub_zero, sub_zero, ← sinhc_of_ne_zero hxp.ne', sinhc_abs] at h
  rw [← h, ← Real.cosh_abs (x := x)]
  exact Real.cosh_le_cosh.mpr (by simpa [abs_of_pos ht.1] using ht.2.le)

theorem monotoneOn_sinhc : MonotoneOn sinhc (Ici 0) := by
  refine
    monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_sinhc.continuousOn
      (fun x _ => (analyticAt_sinhc x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  apply nonneg_of_mul_nonneg_right _ hx
  rw [mul_deriv_sinhc]
  exact sub_nonneg.mpr (sinhc_le_cosh x)

private theorem deriv_sinhc_neg (x : ℝ) : deriv sinhc (-x) = -deriv sinhc x := by
  by_cases hx : x = 0
  · simp [hx]
  have h := mul_deriv_sinhc (-x)
  rw [Real.cosh_neg, sinhc_neg, ← mul_deriv_sinhc x] at h
  apply mul_left_cancel₀ hx
  linarith [h]

/-- Pointwise domination of the derivative by the hyperbolic sinc. -/
theorem abs_deriv_sinhc_le (x : ℝ) : |deriv sinhc x| ≤ sinhc x := by
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : |deriv sinhc t| ≤ sinhc t := by
    rcases ht.eq_or_lt with hzero | hpos
    · simp [← hzero]
    have hd : 0 ≤ deriv sinhc t := by
      apply nonneg_of_mul_nonneg_right _ hpos
      rw [mul_deriv_sinhc]
      exact sub_nonneg.mpr (sinhc_le_cosh t)
    have hc : 1 ≤ sinhc t := by
      simpa only [sinhc_zero] using monotoneOn_sinhc (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
    have he : Real.exp (-t) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
    rw [abs_of_nonneg hd]
    apply (mul_le_mul_iff_right₀ hpos).1
    rw [mul_deriv_sinhc, mul_sinhc]
    linarith [Real.cosh_sub_sinh (x := t)]
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg x hx
  simpa [deriv_sinhc_neg] using hnonneg (-x) (neg_nonneg.mpr hx.le)

/-- The radial hyperbolic cosine in the squared radial coordinate. -/
def coshSqrt (q : ℝ) : ℝ :=
  Real.cosh (Real.sqrt q)

@[simp]
theorem coshSqrt_sq (x : ℝ) : coshSqrt (x ^ 2) = Real.cosh x := by
  rw [coshSqrt, Real.sqrt_sq_eq_abs, Real.cosh_abs]

theorem continuous_coshSqrt : Continuous coshSqrt :=
  Real.continuous_cosh.comp Real.continuous_sqrt

theorem hasDerivAt_coshSqrt {q : ℝ} (hq : 0 < q) :
    HasDerivAt coshSqrt (sinhc (Real.sqrt q) / 2) q := by
  have h := (Real.hasDerivAt_cosh (Real.sqrt q)).comp q (Real.hasDerivAt_sqrt hq.ne')
  change HasDerivAt (Real.cosh ∘ Real.sqrt) (sinhc (Real.sqrt q) / 2) q
  convert h using 1
  rw [sinhc_of_ne_zero (Real.sqrt_pos.2 hq).ne']
  ring

theorem convexOn_coshSqrt : ConvexOn ℝ (Ici 0) coshSqrt := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) continuous_coshSqrt.continuousOn ?_ ?_
  · rw [interior_Ici]
    exact fun x hx => (hasDerivAt_coshSqrt hx).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(hasDerivAt_coshSqrt hx).deriv, (hasDerivAt_coshSqrt hy).deriv]
  exact
    div_le_div_of_nonneg_right
      (monotoneOn_sinhc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hxy))
      (by norm_num)

/-- The scalar chord bound, with squared radii (r^2,s^2) and inner product `d`. -/
theorem coshSqrt_chord {r s d : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : |d| ≤ r * s) :
    coshSqrt (r ^ 2 + s ^ 2 - 2 * d) ≤ Real.cosh r * Real.cosh s - d * sinhc r * sinhc s := by
  rcases eq_or_lt_of_le (mul_nonneg hr hs) with hzero | hpos
  · have hz : d = 0 := abs_eq_zero.mp (le_antisymm (hd.trans hzero.ge) (abs_nonneg d))
    subst d
    rcases mul_eq_zero.mp hzero.symm with hr' | hs'
    · subst r
      simp
    · subst s
      simp
  let u := (r * s + d) / (2 * (r * s))
  let v := (r * s - d) / (2 * (r * s))
  have hden : 0 < 2 * (r * s) := by positivity
  have hu : 0 ≤ u := div_nonneg (by linarith [(abs_le.mp hd).1]) hden.le
  have hv : 0 ≤ v := div_nonneg (by linarith [(abs_le.mp hd).2]) hden.le
  have huv : u + v = 1 := by
    dsimp only [u, v]
    rw [← add_div, show r * s + d + (r * s - d) = 2 * (r * s) by ring, div_self hden.ne']
  have hd' : (v - u) * (r * s) = -d := by
    have hr' : r ≠ 0 := fun hz => by simp [hz] at hpos
    have hs' : s ≠ 0 := fun hz => by simp [hz] at hpos
    dsimp only [u, v]
    field_simp [hr', hs']
    ring
  have hq : u * (r - s) ^ 2 + v * (r + s) ^ 2 = r ^ 2 + s ^ 2 - 2 * d := by
    calc
      _ = (u + v) * (r ^ 2 + s ^ 2) + 2 * ((v - u) * (r * s)) := by ring
      _ = _ := by rw [huv, hd', one_mul]; ring
  have h := convexOn_coshSqrt.2 (sq_nonneg (r - s)) (sq_nonneg (r + s)) hu hv huv
  simp only [smul_eq_mul, hq, coshSqrt_sq, Real.cosh_sub, Real.cosh_add] at h
  refine h.trans_eq ?_
  rw [← mul_sinhc r, ← mul_sinhc s]
  calc
    _ = (u + v) * (Real.cosh r * Real.cosh s) + ((v - u) * (r * s)) * (sinhc r * sinhc s) :=
      by ring
    _ = _ := by rw [huv, hd', one_mul]; ring

/-- The native planar hyperbolic chord inequality for (V=(a,z)), (W=(b,w)). -/
theorem hyperbolicChord (a b z w : ℝ) :
    Real.cosh (Real.sqrt ((a - b) ^ 2 + (z - w) ^ 2)) ≤
      Real.cosh (Real.sqrt (a ^ 2 + z ^ 2)) * Real.cosh (Real.sqrt (b ^ 2 + w ^ 2)) -
        (a * b + z * w) * sinhc (Real.sqrt (a ^ 2 + z ^ 2)) *
          sinhc (Real.sqrt (b ^ 2 + w ^ 2)) := by
  let r := Real.sqrt (a ^ 2 + z ^ 2)
  let s := Real.sqrt (b ^ 2 + w ^ 2)
  have hr : r ^ 2 = a ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hs : s ^ 2 = b ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hd : |a * b + z * w| ≤ r * s := by
    apply le_of_sq_le_sq _ (by dsimp [r, s]; positivity)
    rw [sq_abs, mul_pow, hr, hs]
    nlinarith [sq_nonneg (a * w - b * z)]
  have h := coshSqrt_chord (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hd
  rw [hr, hs,
    show a ^ 2 + z ^ 2 + (b ^ 2 + w ^ 2) - 2 * (a * b + z * w) = (a - b) ^ 2 + (z - w) ^ 2 by
      ring] at h
  exact h

private theorem coshSqrt_secant {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    sinhc (Real.sqrt x) ≤ 2 * ((coshSqrt y - coshSqrt x) / (y - x)) ∧
      2 * ((coshSqrt y - coshSqrt x) / (y - x)) ≤ sinhc (Real.sqrt y) := by
  obtain ⟨t, ht, he⟩ :=
    exists_hasDerivAt_eq_slope coshSqrt (fun q => sinhc (Real.sqrt q) / 2) hxy
      continuous_coshSqrt.continuousOn (fun q hq => hasDerivAt_coshSqrt (hx.trans_lt hq.1))
  have ht' : sinhc (Real.sqrt t) = 2 * ((coshSqrt y - coshSqrt x) / (y - x)) := by linarith
  rw [← ht']
  exact
    ⟨monotoneOn_sinhc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ht.1.le),
      monotoneOn_sinhc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ht.2.le)⟩

private theorem secant_hyperbolic_identity (a b : ℝ) :
    coshSqrt ((a + b) ^ 2) - coshSqrt ((a - b) ^ 2) =
      (((a + b) ^ 2 - (a - b) ^ 2) * (sinhc a * sinhc b)) / 2 := by
  have hf : (a + b) ^ 2 - (a - b) ^ 2 = 4 * a * b := by ring
  rw [coshSqrt_sq, coshSqrt_sq, Real.cosh_add, Real.cosh_sub, hf, ← mul_sinhc a, ←
    mul_sinhc b]
  ring

private theorem quadratic_factor_nonneg {a b : ℝ} (hab : a * b ≠ 0) :
    0 ≤ (sinhc a * sinhc b - sinhc (a - b)) / (a * b) := by
  have h := secant_hyperbolic_identity a b
  rcases lt_or_gt_of_ne hab with hneg | hpos
  · have horder : (a + b) ^ 2 < (a - b) ^ 2 := by nlinarith
    have he :
      2 * ((coshSqrt ((a - b) ^ 2) - coshSqrt ((a + b) ^ 2)) / ((a - b) ^ 2 - (a + b) ^ 2)) =
        sinhc a * sinhc b := by
      field_simp [sub_ne_zero.mpr horder.ne']
      linarith
    have hu := (coshSqrt_secant (sq_nonneg (a + b)) horder).2
    rw [he, Real.sqrt_sq_eq_abs, sinhc_abs] at hu
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hu) hneg.le
  · have horder : (a - b) ^ 2 < (a + b) ^ 2 := by nlinarith
    have he :
      2 * ((coshSqrt ((a + b) ^ 2) - coshSqrt ((a - b) ^ 2)) / ((a + b) ^ 2 - (a - b) ^ 2)) =
        sinhc a * sinhc b := by
      field_simp [sub_ne_zero.mpr horder.ne']
      linarith
    have hl := (coshSqrt_secant (sq_nonneg (a - b)) horder).1
    rw [he, Real.sqrt_sq_eq_abs, sinhc_abs] at hl
    exact div_nonneg (sub_nonneg.mpr hl) hpos.le

private theorem quadratic_coefficient (a b : ℝ) :
    a * (sinhc a * Real.cosh b - deriv sinhc a * Real.sinh b - sinhc (a - b)) =
      b * (sinhc a * sinhc b - sinhc (a - b)) := by
  calc
    _ = (a * sinhc a) * Real.cosh b - (a * deriv sinhc a) * Real.sinh b - a * sinhc (a - b) :=
      by ring
    _ = Real.sinh (a - b) + sinhc a * Real.sinh b - a * sinhc (a - b) := by
      rw [mul_sinhc, mul_deriv_sinhc, Real.sinh_sub]
      ring
    _ = _ := by
      rw [← mul_sinhc (a - b), ← mul_sinhc b]
      ring

/-- Pointwise second-variation bound, with every sign and vanishing argument allowed. -/
theorem hyperbolicChord_secondVariation (a b z w : ℝ) :
    sinhc (a - b) * (z - w) ^ 2 ≤
      (sinhc a * Real.cosh b - deriv sinhc a * Real.sinh b) * z ^ 2 +
          (sinhc b * Real.cosh a - deriv sinhc b * Real.sinh a) * w ^ 2 -
        2 * sinhc a * sinhc b * z * w := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_sub, sinhc_neg, sinhc_zero, one_mul, deriv_sinhc_zero, zero_mul, sub_zero,
      Real.cosh_zero, mul_one, Real.sinh_zero, mul_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr (sinhc_le_cosh b)) (sq_nonneg z)]
  by_cases hb : b = 0
  · subst b
    simp only [sub_zero, sinhc_zero, one_mul, deriv_sinhc_zero, zero_mul, Real.cosh_zero,
      mul_one, Real.sinh_zero, mul_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr (sinhc_le_cosh a)) (sq_nonneg w)]
  let d := sinhc a * sinhc b - sinhc (a - b)
  let k := d / (a * b)
  have hk : 0 ≤ k := quadratic_factor_nonneg (mul_ne_zero ha hb)
  have ha' :
    sinhc a * Real.cosh b - deriv sinhc a * Real.sinh b - sinhc (a - b) = k * b ^ 2 := by
    apply (mul_left_cancel₀ ha)
    unfold k
    rw [quadratic_coefficient]
    change b * d = a * (d / (a * b) * b ^ 2)
    field_simp
  have hb' :
    sinhc b * Real.cosh a - deriv sinhc b * Real.sinh a - sinhc (a - b) = k * a ^ 2 := by
    have h := quadratic_coefficient b a
    rw [show b - a = -(a - b) by ring, sinhc_neg, mul_comm (sinhc b) (sinhc a)] at h
    apply (mul_left_cancel₀ hb)
    rw [h]
    change a * d = b * (d / (a * b) * a ^ 2)
    field_simp
  have hc : d = k * (a * b) := (div_mul_cancel₀ d (mul_ne_zero ha hb)).symm
  have hgap :
    (sinhc a * Real.cosh b - deriv sinhc a * Real.sinh b) * z ^ 2 +
            (sinhc b * Real.cosh a - deriv sinhc b * Real.sinh a) * w ^ 2 -
          2 * sinhc a * sinhc b * z * w -
        sinhc (a - b) * (z - w) ^ 2 =
      k * (b * z - a * w) ^ 2 := by
    calc
      _ =
          (sinhc a * Real.cosh b - deriv sinhc a * Real.sinh b - sinhc (a - b)) * z ^ 2 +
              (sinhc b * Real.cosh a - deriv sinhc b * Real.sinh a - sinhc (a - b)) * w ^ 2 -
            2 * d * z * w :=
        by unfold d; ring
      _ = _ := by rw [ha', hb', hc]; ring
  exact sub_nonneg.mp (hgap ▸ mul_nonneg hk (sq_nonneg (b * z - a * w)))

end C201.AppendixB
