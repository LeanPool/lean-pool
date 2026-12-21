/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellKillingPath
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Exact Taylor coefficient for the constant-coefficient operational path -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

namespace C201.AppendixB.CellKilling

/-- The second-order coefficient on the literal segment from x to x+d. -/
def secondCoefficient (f₂ : ℝ → ℂ) (x d : ℝ) : ℂ :=
  ∫ u in 0..1, (1 - u) • f₂ (x + d * u)

theorem secondCoefficient_bound {f₂ : ℝ → ℂ} {C : ℝ} (C0 : 0 ≤ C) (hb : ∀ x, ‖f₂ x‖ ≤ C)
    (x d : ℝ) : ‖secondCoefficient f₂ x d‖ ≤ C := by
  unfold secondCoefficient
  have h : ‖∫ u in (0 : ℝ)..1, (1 - u) • f₂ (x + d * u)‖ ≤ C * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le zero_le_one] at hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have l := mul_le_mul_of_nonneg_left (hb (x + d * u)) (sub_nonneg.mpr hu.2)
    exact l.trans (by nlinarith only [mul_nonneg hu.1.le C0])
  simpa using h

theorem continuous_secondCoefficient {f₂ : ℝ → ℂ} {C : ℝ} (h₂ : Continuous f₂) (C0 : 0 ≤ C)
    (hb : ∀ x, ‖f₂ x‖ ≤ C) : Continuous (fun xd : ℝ × ℝ => secondCoefficient f₂ xd.1 xd.2) := by
  simp only [secondCoefficient, intervalIntegral.integral_of_le zero_le_one]
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hcont (xd : ℝ × ℝ) : Continuous (fun u : ℝ => (1 - u) • f₂ (xd.1 + xd.2 * u)) := by
    fun_prop
  have hx (u : ℝ) : Continuous (fun xd : ℝ × ℝ => (1 - u) • f₂ (xd.1 + xd.2 * u)) := by
    fun_prop
  apply continuous_of_dominated (μ := μ) (bound := fun _ => C)
  · exact fun xd => (hcont xd).aestronglyMeasurable
  · intro xd
    filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with
      u hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have l := mul_le_mul_of_nonneg_left (hb (xd.1 + xd.2 * u)) (sub_nonneg.mpr hu.2)
    exact l.trans (by nlinarith only [mul_nonneg hu.1.le C0])
  · exact integrable_const _
  · exact Eventually.of_forall hx

theorem secondCoefficient_zero (f₂ : ℝ → ℂ) (x : ℝ) :
    secondCoefficient f₂ x 0 = (1 / 2 : ℝ) • f₂ x := by
  simp only [secondCoefficient, zero_mul, add_zero]
  rw [intervalIntegral.integral_smul_const]
  congr 1
  calc
    (∫ u in (0 : ℝ)..1, 1 - u) = (1 - 1 ^ 2 / 2) - (0 - 0 ^ 2 / 2) := by
      refine
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => u - u ^ 2 / 2)
          (f' := fun u : ℝ => 1 - u) ?_
          ((continuous_const.sub continuous_id).intervalIntegrable _ _)
      intro u _
      convert (hasDerivAt_id u).fun_sub (((hasDerivAt_id u).fun_pow 2).div_const 2) using
          1 <;>
        norm_num [id]
    _ = 1 / 2 := by norm_num

/-- Second-order Taylor identity with a continuous coefficient, valid in
either direction along the real coordinate. -/
theorem cellTaylor {f f₁ f₂ : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (hf₂ : Continuous f₂) (x d : ℝ) :
    f (x + d) - f x = d • f₁ x + d ^ 2 • secondCoefficient f₂ x d := by
  let X (u : ℝ) := x + d * u
  have hX (u : ℝ) : HasDerivAt X d u := by
    simpa only [X, id_eq, mul_one, zero_add] using
      (hasDerivAt_const u x).fun_add ((hasDerivAt_id u).const_mul d)
  have hcX : Continuous X := continuous_iff_continuousAt.mpr fun u => (hX u).continuousAt
  have c₁ : Continuous (f₁ ∘ X) :=
    (continuous_iff_continuousAt.mpr fun u => (hf₁ u).continuousAt).comp hcX
  have c₂ : Continuous (f₂ ∘ X) := hf₂.comp hcX
  have h₁ (u : ℝ) : HasDerivAt (f ∘ X) (d • f₁ (X u)) u := (hf (X u)).scomp u (hX u)
  have h₂ (u : ℝ) : HasDerivAt (f₁ ∘ X) (d • f₂ (X u)) u := (hf₁ (X u)).scomp u (hX u)
  have cd₁ : Continuous (fun u => d • f₁ (X u)) :=
    (continuous_const : Continuous (fun _ : ℝ => d)).smul c₁
  have cd₂ : Continuous (fun u => d • f₂ (X u)) :=
    (continuous_const : Continuous (fun _ : ℝ => d)).smul c₂
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (fun u _ => h₁ u)
      (cd₁.intervalIntegrable 0 1)
  have parts :=
    intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt (u := fun z : ℝ => 1 - z)
      (u' := fun _ => -1) (v := f₁ ∘ X) (v' := fun z => d • f₂ (X z)) (a := (0 : ℝ)) (b := 1)
      (continuous_const.sub continuous_id).continuousOn c₁.continuousOn
      (fun u _ => by
        simpa only [zero_sub, id_eq] using
          (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u))
      (fun u _ => h₂ u) (continuous_const.intervalIntegrable 0 1) (cd₂.intervalIntegrable 0 1)
  simp only [sub_self, sub_zero, zero_smul, one_smul, zero_sub, neg_smul,
    intervalIntegral.integral_neg, sub_neg_eq_add] at parts
  have factored :
    (∫ u in (0 : ℝ)..1, (1 - u) • (d • f₂ (X u))) = d • secondCoefficient f₂ x d := by
    rw [secondCoefficient, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u _
    change (1 - u) • (d • f₂ (X u)) = d • ((1 - u) • f₂ (X u))
    exact smul_comm (1 - u) d _
  rw [factored] at parts
  have hp : (∫ u in (0 : ℝ)..1, f₁ (X u)) = f₁ x + d • secondCoefficient f₂ x d := by
    simp only [Function.comp_apply, X, mul_zero, add_zero] at parts
    rw [parts]
    abel
  have hFTC' : (∫ u in (0 : ℝ)..1, d • f₁ (X u)) = f (x + d) - f x := by
    simpa only [Function.comp_apply, X, mul_one, mul_zero, add_zero] using hFTC
  rw [← hFTC', intervalIntegral.integral_smul, hp, smul_add, smul_smul, pow_two]

end C201.AppendixB.CellKilling
