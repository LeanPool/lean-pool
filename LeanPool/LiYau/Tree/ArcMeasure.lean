/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Segment

/-! # Hausdorff measure in a unit speed coordinate -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Segment
variable (A : Segment X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem map_eq (m : μ = μH[1]) :
    Measure.map A.γ (volume.restrict (Icc 0 A.len)) = μ.restrict A.carrier := by
  subst μ
  ext S hS
  rw [Measure.map_apply A.lip.continuous.measurable hS,
    Measure.restrict_apply (A.lip.continuous.measurable hS),Measure.restrict_apply hS]
  apply le_antisymm
  · have i : A.γ ⁻¹' S ∩ Icc 0 A.len ⊆ A.param '' (S ∩ A.carrier) :=
      fun t h => ⟨A.γ t,⟨h.1,t,h.2,rfl⟩,A.coord h.2⟩
    simpa using (measure_mono (μ := μH[1]) i).trans
      (A.param_lip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) _)
  have i : S ∩ A.carrier ⊆ A.γ '' (A.γ ⁻¹' S ∩ Icc 0 A.len) := by
    rintro z ⟨h,t,k,rfl⟩
    exact ⟨t,⟨h,k⟩,rfl⟩
  simpa using (measure_mono (μ := μH[1]) i).trans
    (A.lip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) _)

theorem ae_iff (m : μ = μH[1]) {p : X → Prop} :
    (∀ᵐ x ∂μ.restrict A.carrier, p x) ↔
      ∀ᵐ t ∂volume.restrict (Icc 0 A.len), p (A.γ t) := by
  constructor
  · rw [← A.map_eq m]; exact ae_of_ae_map A.lip.continuous.measurable.aemeasurable
  intro hp
  rw [MeasureTheory.ae_iff,Measure.restrict_apply' measurableSet_Icc] at hp
  rw [MeasureTheory.ae_iff,Measure.restrict_apply' A.compact.measurableSet,m]
  have i : {x | ¬ p x} ∩ A.carrier ⊆ A.γ '' ({t | ¬ p (A.γ t)} ∩ Icc 0 A.len) := by
    rintro z ⟨h,t,k,rfl⟩
    exact ⟨t,⟨h,k⟩,rfl⟩
  apply nonpos_iff_eq_zero.mp
  simpa [hp] using (measure_mono (μ := μH[1]) i).trans
    (A.lip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) _)

end Segment
end Tree
end
end LiYau
