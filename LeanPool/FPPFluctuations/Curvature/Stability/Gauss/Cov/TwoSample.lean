/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Covariance as an integral over two independent samples. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

theorem covariance_eq_half_integral_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] =
      (1 / 2) * ∫ z, (X z.1 - X z.2) * (Y z.1 - Y z.2) ∂(μ.prod μ) := by
  have h₁ : Integrable (fun z : Ω × Ω => X z.1 * Y z.1) (μ.prod μ) :=
    (hX.comp_fst μ).integrable_mul (hY.comp_fst μ)
  have h₂ : Integrable (fun z : Ω × Ω => X z.1 * Y z.2) (μ.prod μ) :=
    (hX.comp_fst μ).integrable_mul (hY.comp_snd μ)
  have h₃ : Integrable (fun z : Ω × Ω => Y z.1 * X z.2) (μ.prod μ) :=
    (hY.comp_fst μ).integrable_mul (hX.comp_snd μ)
  have h₄ : Integrable (fun z : Ω × Ω => X z.2 * Y z.2) (μ.prod μ) :=
    (hX.comp_snd μ).integrable_mul (hY.comp_snd μ)
  have heq (z : Ω × Ω) :
      (X z.1 - X z.2) * (Y z.1 - Y z.2) =
        X z.1 * Y z.1 - X z.1 * Y z.2 - Y z.1 * X z.2 + X z.2 * Y z.2 := by ring
  simp_rw [heq]
  have hadd := integral_add' ((h₁.sub h₂).sub h₃) h₄
  have hsub := integral_sub' (h₁.sub h₂) h₃
  have hsub' := integral_sub' h₁ h₂
  simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub hsub'
  rw [hadd, hsub, hsub', integral_prod_mul X Y, integral_prod_mul Y X,
    covariance_eq_sub hX hY]
  have hfst : (∫ z : Ω × Ω, X z.1 * Y z.1 ∂(μ.prod μ)) = ∫ x, X x * Y x ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := μ) (fun x => X x * Y x) (fun _ => (1 : ℝ))
  have hsnd : (∫ z : Ω × Ω, X z.2 * Y z.2 ∂(μ.prod μ)) = ∫ x, X x * Y x ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := μ) (fun _ => (1 : ℝ)) (fun x => X x * Y x)
  rw [hfst, hsnd]
  change (∫ x, X x * Y x ∂μ) - _ = _
  ring

end FPPCurvature
