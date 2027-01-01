/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.L2Space
public import LeanPool.LiYau.Tree.ArcMeasure

/-! # Restriction of L² functions to a compact segment -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Segment
variable (A : Segment X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
local notation "ℓ" => (μH[1] : Measure X)

/-- Lebesgue measure restricted to the closed parameter interval of the segment. -/
abbrev line := volume.restrict (Icc 0 A.len)

theorem preserving : MeasurePreserving A.γ A.line ((ℓ).restrict A.carrier) :=
  ⟨A.lip.continuous.measurable,A.map_eq rfl⟩

/-- Restricting the length measure to this segment yields a measure dominated by length. -/
theorem restrict_le_one_smul : (ℓ).restrict A.carrier ≤ (1 : ℝ≥0∞) • ℓ := by
  simpa using Measure.restrict_le_self (μ := ℓ) (s := A.carrier)

/-- Pull a length-measure L² function back along the segment to its parameter interval. -/
def pull : Lp ℝ 2 ℓ →L[ℝ] Lp ℝ 2 A.line :=
  (Lp.compMeasurePreservingₗᵢ ℝ A.γ A.preserving).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top A.restrict_le_one_smul)

theorem pull_ae (w : Lp ℝ 2 ℓ) : ⇑(A.pull w) =ᵐ[A.line] ⇑w ∘ A.γ := by
  let v : Lp ℝ 2 ((ℓ).restrict A.carrier) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top A.restrict_le_one_smul w
  apply (Lp.coeFn_compMeasurePreserving v A.preserving).trans
  exact (A.ae_iff rfl (p := fun x => v x = w x)).mp
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top A.restrict_le_one_smul w)

theorem pull_sq (w : Lp ℝ 2 ℓ) :
    ‖A.pull w‖^2 = ∫ x in A.carrier, (w x)^2 ∂ℓ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← A.map_eq rfl,
    integral_map A.lip.continuous.measurable.aemeasurable (show AEStronglyMeasurable
      (fun x => w x ^ 2) _ from ((Lp.stronglyMeasurable w).pow 2).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [A.pull_ae w] with t h
  simp [h,pow_two]

theorem pull_le (w : Lp ℝ 2 ℓ) : ‖A.pull w‖^2 ≤ ‖w‖^2 := by
  rw [A.pull_sq,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,← pow_two]
  exact setIntegral_le_integral (Lp.memLp w).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)

end Segment
end Tree
end
end LiYau
