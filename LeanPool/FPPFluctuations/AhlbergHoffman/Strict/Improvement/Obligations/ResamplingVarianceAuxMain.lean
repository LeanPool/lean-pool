/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ResamplingVarianceAuxIdentity

/-!
# Helpers for `resampling_variance_bound`: assembly

The sum over coordinates of the resampling identities is `E[fn · ∑_i weight(τ_i)]`; Cauchy--Schwarz
with
`|fn| ≤ B` and the second moment `|ι| (p_H + p_H² / p_L)` of the centered sum gives the bound.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.ResamplingVarianceAux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The resampling identity and the Cauchy--Schwarz bound for the sum of single low replacements. -/
theorem resampling_variance_bound_aux (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (bHi ℓ : ℝ≥0) (hℓ
  : ℓ < bHi)
    (hL : 0 < ν (Set.Iic ℓ)) (B : ℝ) (fn : (ι → ℝ≥0) → ℝ) (hfm : Measurable fn) (hf0 : ∀ τ, 0 ≤
      fn τ)
    (hfB : ∀ τ, fn τ ≤ B) :
    ∑ i : ι, ∫ τ, Set.indicator {τ : ι → ℝ≥0 | bHi < τ i}
        (fun τ => (∫ u, fn (Function.update τ i u) ∂((ν (Set.Iic ℓ))⁻¹ • ν.restrict (Set.Iic ℓ))) -
          fn τ) τ
        ∂(Measure.pi fun _ : ι => ν) ≤
      B * Real.sqrt ((Fintype.card ι : ℝ) *
        ((ν (Set.Ioi bHi)).toReal + (ν (Set.Ioi bHi)).toReal ^ 2 / (ν (Set.Iic ℓ)).toReal)) := by
  have hB0 : 0 ≤ B := (hf0 fun _ => 0).trans (hfB _)
  have hfabs : ∀ τ, |fn τ| ≤ B := fun τ => by rw [abs_of_nonneg (hf0 τ)]; exact hfB τ
  set M := (ν (Set.Ioi bHi)).toReal / (ν (Set.Iic ℓ)).toReal + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hwm : ∀ i : ι, Measurable fun τ : ι → ℝ≥0 => weight ν bHi ℓ (τ i) := fun i =>
    (measurable_weight ν bHi ℓ).comp (measurable_pi_apply i)
  have hSm : Measurable fun τ : ι → ℝ≥0 => ∑ i : ι, weight ν bHi ℓ (τ i) :=
    Finset.measurable_sum _ fun i _ => hwm i
  have hSC : ∀ τ : ι → ℝ≥0, |∑ i : ι, weight ν bHi ℓ (τ i)| ≤ Fintype.card ι * M := fun τ => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : ι, |weight ν bHi ℓ (τ i)| ≤ ∑ _i : ι, M :=
          Finset.sum_le_sum fun i _ => abs_weight_le ν bHi ℓ _
      _ = Fintype.card ι * M := by simp
  calc _ = ∑ i : ι, ∫ τ, fn τ * weight ν bHi ℓ (τ i) ∂(Measure.pi fun _ : ι => ν) :=
        Finset.sum_congr rfl fun i _ => integral_term (bHi := bHi) hfm hfabs hL i
    _ = ∫ τ, fn τ * ∑ i : ι, weight ν bHi ℓ (τ i) ∂(Measure.pi fun _ : ι => ν) := by
        rw [← integral_finsetSum]
        · simp_rw [Finset.mul_sum]
        · intro i _
          exact integrable_of_abs_le (C := B * M) (hfm.mul (hwm i)) fun τ => by
            rw [abs_mul]
            exact mul_le_mul (hfabs τ) (abs_weight_le ν bHi ℓ _) (abs_nonneg _) hB0
    _ ≤ B * Real.sqrt (∫ τ, (∑ i : ι, weight ν bHi ℓ (τ i)) ^ 2 ∂(Measure.pi fun _ : ι => ν)) :=
        integral_mul_le_sqrt _ hfm hSm hB0 hfabs hSC
    _ = _ := by rw [integral_weight_sum_sq ν bHi ℓ hℓ hL]

end AhlbergHoffman.Strict.Improvement.ResamplingVarianceAux
