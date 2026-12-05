/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FeynmanKacTaylor
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# C187 Pass B, Lemma 3: the free Brownian endpoint bound

This module uses the specified endpoint density to control evaluation of an
L² class at a free Brownian endpoint.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace C187

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem realL2Size_lp_eq_norm {ν : Measure X} (f : X →₂[ν] ℝ) :
    realL2Size ν f = ‖f‖ := by
  unfold realL2Size
  rw [← Real.sqrt_sq (norm_nonneg f)]
  congr 1
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem square_integrable {ν : Measure X} {f : X → ℝ} (hf : MemLp f 2 ν) :
    Integrable (fun x => ‖f x‖ ^ 2) ν := by
  have h := (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (show (2 : ℝ≥0∞) ≠ 0 by norm_num) (show (2 : ℝ≥0∞) ≠ ∞ by norm_num)).2 hf
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- An endpoint law dominated by a density bounded above by `C` maps the input
L² class into L² of path space with norm factor `√C`. -/
theorem endpoint_l2_of_density_bound (μ : Measure Ω) (ν : Measure X)
    (endpoint : Ω → X) (hEndpoint : AEMeasurable endpoint μ)
    (density : X → ℝ≥0∞) {C : ℝ} (hC : 0 ≤ C)
    (hDensity : ∀ᵐ x ∂ν, density x ≤ ENNReal.ofReal C)
    (hLaw : Measure.map endpoint μ = ν.withDensity density) (f : X →₂[ν] ℝ) :
    MemLp (fun ω => f (endpoint ω)) 2 μ ∧
      realL2Size μ (fun ω => f (endpoint ω)) ≤ Real.sqrt C * ‖f‖ := by
  have hdom : Measure.map endpoint μ ≤ (ENNReal.ofReal C) • ν := by
    rw [hLaw, ← withDensity_const]
    exact withDensity_mono hDensity
  have hfBound := (Lp.memLp f).smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  have hfLaw := hfBound.mono_measure hdom
  refine ⟨hfLaw.comp_of_map hEndpoint, ?_⟩
  unfold realL2Size
  rw [← integral_map hEndpoint (square_integrable hfLaw).aestronglyMeasurable]
  calc
    _ ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂(ENNReal.ofReal C) • ν) := by
      apply Real.sqrt_le_sqrt
      exact integral_mono_measure hdom (Eventually.of_forall fun x => sq_nonneg ‖f x‖)
        (square_integrable hfBound)
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul,
        Real.sqrt_mul hC, ← realL2Size, realL2Size_lp_eq_norm]

/-- Free Brownian density in dimension `d`, for generator `Δ/2`. -/
noncomputable def freeEndpointDensity (d : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * t))

/-- The square-root prefactor of the free Brownian density is the `t^(-d/4)`
smoothing factor. In the manuscript `d = 2L`. The density identification is a
hypothesis about the prescribed configuration-space Brownian law. -/
theorem free_brownian_endpoint_l2_bound (μ : Measure Ω) (d : ℕ) (t : ℝ) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) (endpoint : Ω → EuclideanSpace ℝ (Fin d))
    (hEndpoint : AEMeasurable endpoint μ)
    (hLaw : Measure.map endpoint μ =
      volume.withDensity (fun y => ENNReal.ofReal (freeEndpointDensity d t x y)))
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    MemLp (fun ω => f (endpoint ω)) 2 μ ∧
      realL2Size μ (fun ω => f (endpoint ω)) ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 4) * ‖f‖ := by
  let C := (2 * Real.pi * t) ^ (-(d : ℝ) / 2)
  have hbase : 0 ≤ 2 * Real.pi * t := by positivity
  have hC : 0 ≤ C := Real.rpow_nonneg hbase _
  have hDensity :
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ENNReal.ofReal (freeEndpointDensity d t x y) ≤ ENNReal.ofReal C := by
    apply Eventually.of_forall
    intro y
    apply ENNReal.ofReal_le_ofReal
    unfold freeEndpointDensity
    apply mul_le_of_le_one_right hC
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hResult := endpoint_l2_of_density_bound μ volume endpoint hEndpoint _ hC hDensity hLaw f
  have hroot : Real.sqrt C = (2 * Real.pi * t) ^ (-(d : ℝ) / 4) := by
    unfold C
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbase]
    congr 1
    ring
  simpa only [hroot] using hResult

end C187
