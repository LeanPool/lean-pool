/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Removing the conditioning in (e:mom) and summing the resulting bounds over radii. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

/-- A moment bound for each exterior with almost surely finite infima gives the same
bound in the unrestricted product field. -/
theorem encounter_lintegral_le_of_refill {ι : Type*} (ν : ι → Measure ℝ≥0)
    [∀ e, IsProbabilityMeasure (ν e)] (S : Set ι) (V : (ι → ℝ≥0) → ℝ≥0∞)
    (hV : Measurable V) (finite : Fin 2 → (ι → ℝ≥0) → Prop)
    (hf : ∀ J, ∀ᵐ ω ∂Measure.infinitePi ν, finite J ω)
    (C : ℝ≥0∞)
    (hbound : ∀ x, (∀ J, ∀ᵐ ξ ∂Measure.infinitePi ν, finite J (refill S x ξ)) →
      (∫⁻ ξ, V (refill S x ξ) ∂Measure.infinitePi ν) ≤ C) :
    (∫⁻ ω, V ω ∂Measure.infinitePi ν) ≤ C := by
  rw [← lintegral_condOutsideLIntegral ν S hV]
  have hae : ∀ᵐ x ∂Measure.infinitePi ν, ∀ J, ∀ᵐ ξ ∂Measure.infinitePi ν,
      finite J (refill S x ξ) :=
    ae_all_iff.mpr fun J => ae_ae_refill ν S (hf J)
  calc
    _ ≤ (∫⁻ _ω, C ∂Measure.infinitePi ν) := lintegral_mono_ae (hae.mono hbound)
    _ = C := by simp

/-- The nonnegative (L^p) seminorm, in the form used for the finite sum over radii. -/
@[expose] noncomputable def encounterMomentRoot {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ℝ) (V : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, V ω ^ p ∂P) ^ (1 / p)

theorem encounterMomentRoot_sum_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 1 ≤ p) (S : Finset ι) (V : ι → Ω → ℝ≥0∞) (hV : ∀ i, Measurable (V i)) :
    encounterMomentRoot P p (∑ i ∈ S, V i) ≤ ∑ i ∈ S, encounterMomentRoot P p (V i) := by
  classical
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  induction S using Finset.induction_on with
  | empty => simp [encounterMomentRoot, hp₀]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (ENNReal.lintegral_Lp_add_le (hV i).aemeasurable ?_ hp).trans (add_le_add_right ih _)
    change AEMeasurable (fun ω => (∑ j ∈ S, V j) ω) P
    simp only [Finset.sum_apply]
    exact (Finset.measurable_sum S (fun j _ => hV j)).aemeasurable

end FPPCurvature
