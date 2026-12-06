/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173FiniteVectorMoments
public import LeanPool.C173.C173InitialNoiseMoments
import Mathlib.Tactic.Ring

/-!
# Moments of finite-dimensional Brownian increments

The positive-order moment of the spatial maximum of scaled Brownian increments
has the Gaussian time scaling needed for the additive-noise remainder estimates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace C173.Brownian

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The finite-coordinate Brownian step has all positive absolute moments.
The explicit moment bound is a constant times the gap to the `q/2` power. -/
theorem scaled_increment_moment_bound (B : ι → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) μ) (c : ℝ) {q : ℝ} (hq : 0 < q)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω ↦ ‖(fun i ↦ c * (B i t ω - B i s ω))‖ ^ q) μ ∧
      (∫ ω, ‖(fun i ↦ c * (B i t ω - B i s ω))‖ ^ q ∂μ) ≤
        ((Fintype.card ι : ℝ) * |c| ^ q * ∫ x, |x| ^ q ∂gaussianReal 0 1) *
          ((t : ℝ) - (s : ℝ)) ^ (q / 2) := by
  let v : ℝ≥0 := nndist (t : ℝ) (s : ℝ)
  let X (ω : Ω) (i : ι) := c * (B i t ω - B i s ω)
  let moment := ∫ x, |x| ^ q ∂gaussianReal 0 1
  have hLaw (i : ι) : HasLaw (fun ω ↦ B i t ω - B i s ω) (gaussianReal 0 v) μ :=
    (hB i).hasLaw_sub t s
  have hLp (i : ι) : MemLp (fun ω ↦ X ω i) (ENNReal.ofReal q) μ :=
    ((hLaw i).memLp (memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top)).const_mul c
  obtain ⟨hint, hbound⟩ := integral_pi_norm_rpow_le_sum X hq hLp
  have hcoord (i : ι) : (∫ ω, ‖X ω i‖ ^ q ∂μ) ≤ (|c| * Real.sqrt (v : ℝ)) ^ q * moment := by
    simpa only [X, moment, Real.norm_eq_abs] using
      (C173.scaledGaussian_abs_rpow_moment (hLaw i) c hq.le le_rfl).2
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  have hv : (v : ℝ) = (t : ℝ) - (s : ℝ) := by
    dsimp [v]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hstR)]
  have hsqrt : Real.sqrt (v : ℝ) ^ q = ((t : ℝ) - (s : ℝ)) ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul v.coe_nonneg, hv]
    congr 1
    ring
  refine ⟨hint, hbound.trans ?_⟩
  calc
    _ ≤ ∑ _ : ι, (|c| * Real.sqrt (v : ℝ)) ^ q * moment :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (Fintype.card ι : ℝ) * ((|c| * Real.sqrt (v : ℝ)) ^ q * moment) := by simp
    _ = _ := by
      rw [Real.mul_rpow (abs_nonneg _) (Real.sqrt_nonneg _), hsqrt]
      dsimp [moment]
      ring

/-- The unscaled coordinate Wiener paths have the same gap scaling, with a constant
depending only on the moment order and the number of coordinates. -/
theorem increment_moment_bound (B : ι → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) μ) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s t : ℝ≥0}, s ≤ t →
      Integrable (fun ω ↦ ‖(fun i ↦ B i t ω - B i s ω)‖ ^ q) μ ∧
        (∫ ω, ‖(fun i ↦ B i t ω - B i s ω)‖ ^ q ∂μ) ≤
          C * ((t : ℝ) - (s : ℝ)) ^ (q / 2) := by
  let C := (Fintype.card ι : ℝ) * ∫ x, |x| ^ q ∂gaussianReal 0 1
  have hmoment : 0 ≤ ∫ x, |x| ^ q ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨C, mul_nonneg (Nat.cast_nonneg _) hmoment, fun {s t} hst ↦ ?_⟩
  simpa only [C, one_mul, abs_one, Real.one_rpow, mul_one] using
    scaled_increment_moment_bound B hB 1 hq hst

end C173.Brownian
