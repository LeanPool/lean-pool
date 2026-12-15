/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.CompactDeterminacy

/-! # Eq14 Compact Interval Moment Uniqueness -/

public section
noncomputable section
open Set MeasureTheory

namespace C181Broader

/-- Hausdorff uniqueness for finite measures on the compact value interval:
power moments, including the equal total mass (the zero moment), determine
the measure. No strict comparison or profile convergence is assumed. -/
theorem eq14_compact_interval_measure_eq_of_power_moments (B : ℝ)
    (μ ν : Measure ↥(Icc (0 : ℝ) B)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hMom : ∀ k : ℕ,
      (∫ x, (x.val : ℝ)^k ∂μ) = ∫ x, (x.val : ℝ)^k ∂ν) : μ = ν := by
  let K := Icc (0 : ℝ) B
  have hK : IsCompact K := isCompact_Icc
  have hCoe : MeasurableEmbedding (Subtype.val : K → ℝ) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  have hPreimage : (Subtype.val : K → ℝ) ⁻¹' Kᶜ = ∅ := by
    rw [preimage_compl, Subtype.coe_preimage_self, compl_univ]
  have hSupport (ξ : Measure K) : (ξ.map (Subtype.val : K → ℝ)) Kᶜ = 0 := by
    rw [hCoe.map_apply, hPreimage, measure_empty]
  refine hCoe.map_injective (TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support hK
    (hSupport μ) (hSupport ν) ?_)
  intro k
  rw [hCoe.integral_map, hCoe.integral_map]
  exact hMom k

end C181Broader
