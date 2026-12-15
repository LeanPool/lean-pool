/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileRootSquare
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Transporting exact measure expectations through a strong root tangent -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace C173.Call47

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y}

/-- An exact dominated family differentiates against every bounded test on
a measurable projection. This concerns the law itself, not just a chosen
representative, and works on right-sided parameter domains. -/
theorem nativeRootSquare_tested_map_deriv {s : Set ℝ} {x : ℝ} (hx : x ∈ s)
    {f : ℝ → Lp ℝ 2 ν} {g : Lp ℝ 2 ν} (h : HasDerivWithinAt f g s x)
    (μ : ℝ → Measure Y)
    (hLaw : ∀ t ∈ s, μ t = ν.withDensity (fun y ↦ ENNReal.ofReal ((f t y) ^ 2)))
    (project : Y → Z) (hproject : Measurable project)
    (ψ : Z → ℝ) (hψ : Measurable ψ) {C : ℝ} (hC : ∀ z, ‖ψ z‖ ≤ C) :
    HasDerivWithinAt (fun t ↦ ∫ z, ψ z ∂(μ t).map project)
      (2*(∫ y, ψ (project y)*(f x y*g y) ∂ν)) s x := by
  let F : Y → ℝ := ψ ∘ project
  have hF : MemLp F ∞ ν := memLp_top_of_bound (hψ.comp hproject).aestronglyMeasurable C
    (Eventually.of_forall fun y ↦ hC (project y))
  let φ := hF.toLp F
  have hφ : φ =ᵐ[ν] F := hF.coeFn_toLp
  have hD := nativeRootSquare_boundedProbe_deriv h φ
  have hT : 2*(∫ y, φ y*(f x y*g y) ∂ν) = 2*(∫ y, F y*(f x y*g y) ∂ν) := by
    congr 1
    apply integral_congr_ae
    filter_upwards [hφ] with y hy
    rw [hy]
  rw [hT] at hD
  have hf (t : ℝ) (ht : t ∈ s) : (∫ z, ψ z ∂(μ t).map project) =
      ∫ y, φ y*(f t y)^2 ∂ν := by
    rw [integral_map hproject.aemeasurable hψ.aestronglyMeasurable,hLaw t ht]
    have hAe : AEMeasurable (fun y ↦ ENNReal.ofReal ((f t y)^2)) ν :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable (f t)).aemeasurable.pow_const 2)
    rw [integral_withDensity_eq_integral_toReal_smul₀ hAe
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hφ] with y hy
    change (ENNReal.ofReal ((f t y)^2)).toReal * F y = φ y*(f t y)^2
    rw [ENNReal.toReal_ofReal (sq_nonneg _),hy,mul_comm]
  exact hD.congr hf (hf x hx)

end C173.Call47
