/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Graphs and the integral of a power of the radius of curvature

Curves are graphs `y = y(x)` over an interval, with a continuous second derivative. The energy
`energy m` integrates an unsigned curvature density. At nonzero curvature it agrees with the
density of the radius-power integral `∫ rᵐ ds`. For positive `m` the Lean density is zero at
zero curvature by the convention for real powers of zero. For `m = -2` this energy is the
elastic, or one-dimensional Willmore, energy.

A wave of small amplitude and high frequency can be added to a curve without a change of its ends
and end tangents (`Curve.wave`).
-/

@[expose] public section

namespace CurvaturePower

open Real MeasureTheory Set

variable {a b : ℝ}

/-- A curve over the abscissae from `a` to `b`: the ordinate `y`, with `p = dy/dx` and
`q = dp/dx`, the latter continuous. -/
structure Curve (a b : ℝ) where
  /-- the ordinate -/
  y : ℝ → ℝ
  /-- the slope -/
  p : ℝ → ℝ
  /-- the second derivative -/
  q : ℝ → ℝ
  dy : ∀ x ∈ Icc a b, HasDerivWithinAt y (p x) (Icc a b) x
  dp : ∀ x ∈ Icc a b, HasDerivWithinAt p (q x) (Icc a b) x
  cq : ContinuousOn q (Icc a b)

/-- Two curves with the same ends and the same tangents there. -/
def SameEnds (γ γ' : Curve a b) : Prop :=
  γ'.y a = γ.y a ∧ γ'.y b = γ.y b ∧ γ'.p a = γ.p a ∧ γ'.p b = γ.p b

/-- The unsigned version of Euler's density in E99 § 5, using `|q|` for the second derivative
factor. For `q ≠ 0` it satisfies `rᵐ ds = density m p q dx`. -/
noncomputable def density (m p q : ℝ) : ℝ := (1 + p ^ 2) ^ ((3 * m + 1) / 2) * |q| ^ (-m)

/-- The integral of the unsigned density along the graph. -/
noncomputable def energy (m : ℝ) (γ : Curve a b) : ℝ := ∫ x in a..b, density m (γ.p x) (γ.q x)

/-- At nonzero curvature the integrand is `rᵐ √(1 + p²)`, with `r = (1 + p²)^(3/2)/|q|`. -/
theorem density_eq (m p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    density m p q = ((1 + p ^ 2) ^ (3 / 2 : ℝ) / |q|) ^ m * √(1 + p ^ 2) := by
  have h : 0 < 1 + p ^ 2 := by positivity
  have hq' : 0 < |q| := abs_pos.2 hq
  rw [density, div_rpow (by positivity) hq'.le, ← rpow_mul h.le, sqrt_eq_rpow, rpow_neg hq'.le,
    show (3 * m + 1) / 2 = 3 / 2 * m + 1 / 2 by ring, rpow_add h]
  ring

theorem density_nonneg (m p q : ℝ) : 0 ≤ density m p q := by unfold density; positivity

theorem Curve.continuousOn_slope (γ : Curve a b) : ContinuousOn γ.p (Icc a b) :=
  fun x hx ↦ (γ.dp x hx).continuousWithinAt

theorem Curve.integrable (γ : Curve a b) (hab : a ≤ b) {m : ℝ} (hm : m < 0) :
    IntervalIntegrable (fun x ↦ density m (γ.p x) (γ.q x)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine ContinuousOn.mul ?_ ?_
  · exact ((γ.continuousOn_slope.pow 2).const_add 1).rpow_const fun x _ ↦
      Or.inl (by simp only [Pi.pow_apply]; positivity)
  · exact γ.cq.abs.rpow_const fun x _ ↦ Or.inr (by linarith)

/-- The curve with the wave `A(1 − cos ω(x − a))/ω` added to its ordinates. -/
noncomputable def Curve.wave (γ : Curve a b) (A ω : ℝ) (hω : ω ≠ 0) : Curve a b where
  y x := γ.y x + A * (1 - cos (ω * (x - a))) / ω
  p x := γ.p x + A * sin (ω * (x - a))
  q x := γ.q x + A * ω * cos (ω * (x - a))
  dy x hx := by
    have h1 : HasDerivAt (fun x ↦ ω * (x - a)) ω x := by
      simpa using ((hasDerivAt_id' x).sub_const a).const_mul ω
    have h2 := (((h1.cos.const_sub 1).const_mul A).div_const ω).hasDerivWithinAt (s := Icc a b)
    refine ((γ.dy x hx).add h2).congr_deriv ?_
    field_simp
  dp x hx := by
    have h1 : HasDerivAt (fun x ↦ ω * (x - a)) ω x := by
      simpa using ((hasDerivAt_id' x).sub_const a).const_mul ω
    refine ((γ.dp x hx).add (h1.sin.const_mul A).hasDerivWithinAt).congr_deriv ?_
    ring
  cq := γ.cq.add (by fun_prop)

/-- A whole number of waves between the two ends. -/
noncomputable def frequency (a b : ℝ) (k : ℕ) : ℝ := 2 * π * (k + 1) / (b - a)

theorem frequency_pos (hab : a < b) (k : ℕ) : 0 < frequency a b k := by
  have := sub_pos.2 hab
  unfold frequency
  positivity

theorem frequency_end (hab : a < b) (k : ℕ) :
    frequency a b k * (b - a) = ((k + 1 : ℕ) : ℝ) * (2 * π) := by
  have := (sub_pos.2 hab).ne'
  unfold frequency
  push_cast
  field_simp

theorem tendsto_frequency (hab : a < b) :
    Filter.Tendsto (frequency a b) Filter.atTop Filter.atTop := by
  have h : 0 < 2 * π / (b - a) := div_pos two_pi_pos (sub_pos.2 hab)
  refine ((Filter.tendsto_atTop_add_const_right _ (1 : ℝ)
    tendsto_natCast_atTop_atTop).const_mul_atTop h).congr fun k ↦ ?_
  unfold frequency
  ring

theorem wave_ends (hab : a < b) (γ : Curve a b) (A : ℝ) (k : ℕ) :
    SameEnds γ (γ.wave A (frequency a b k) (frequency_pos hab k).ne') := by
  have h1 : cos (frequency a b k * (b - a)) = 1 := by rw [frequency_end hab, cos_nat_mul_two_pi]
  have h2 : sin (frequency a b k * (b - a)) = 0 := by
    rw [frequency_end hab, ← mul_assoc]
    exact_mod_cast sin_nat_mul_pi ((k + 1) * 2)
  simp [SameEnds, Curve.wave, h1, h2]

/-- The square of the cosine over whole waves. -/
theorem integral_cos_wave (hab : a < b) (k : ℕ) :
    ∫ x in a..b, cos (frequency a b k * (x - a)) ^ 2 = (b - a) / 2 := by
  have hω := (frequency_pos hab k).ne'
  have h2 : sin (frequency a b k * (b - a)) = 0 := by
    rw [frequency_end hab, ← mul_assoc]
    exact_mod_cast sin_nat_mul_pi ((k + 1) * 2)
  have h := intervalIntegral.integral_comp_mul_sub (a := a) (b := b) (fun x ↦ cos x ^ 2) hω
    (frequency a b k * a)
  simp only [← mul_sub] at h
  rw [h, integral_cos_sq, h2]
  simp only [sub_self, mul_zero, sin_zero, sub_zero, smul_eq_mul, zero_add]
  field_simp

theorem exists_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ C, 0 < C ∧ ∀ x ∈ Icc a b, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max C 1, by positivity, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

end CurvaturePower
