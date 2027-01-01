/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartFields
public import LeanPool.LiYau.Vector.Carries

/-! # Transport of controls through the coordinate patch -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
local notation "J" => 𝓘(ℝ,E)
variable {ι : Type*} {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ, E) E} {x : X} {z : E}
open VectorField
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)
omit [BorelSpace X] [BorelSpace E] [ν.IsAddHaarMeasure]
variable {β : Type*} {W : ι ⊕ β → Field 𝓘(ℝ, E) E} {U : Set E}
namespace DensityChart
variable (h : DensityChart I μ ν e ρ)
include h

omit [FiniteDimensional ℝ E] in
theorem inverse_push (a : ChartFields V Y e) (j : z ∈ e.target) (i : ι) :
    mfderiv J I e.symm z ((Y i).val z) = (V i).val (e.symm z) := by
  obtain ⟨x,b,rfl⟩ : ∃ x ∈ e.source, e x = z := ⟨_,e.map_target j,e.right_inv j⟩
  have g : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds b] with y u
    exact e.left_inv u
  rw [← a x b i,← mfderiv_comp_apply x ((h.inverse _ j).mdifferentiableAt (by simp))
    ((h.forward _ b).mdifferentiableAt (by simp)),g.mfderiv_eq,mfderiv_id,e.left_inv b]
  rfl

variable [Fintype ι] [Fintype β]

omit [FiniteDimensional ℝ E] in
theorem carry_in (a : ChartFields V Y e)
    (b : ∀ z ∈ U, ∀ i, (W (.inl i)).val z = (Y i).val z) :
    Carries V W e (e.source ∩ e ⁻¹' U) := by
  intro x i
  refine ⟨(h.forward x i.1).mdifferentiableAt (by simp),fun α j =>
    ⟨Sum.elim α (fun _ => 0),by simpa [Fintype.sum_sum_type] using j,?_⟩⟩
  simp [map_sum,map_smul,Fintype.sum_sum_type,b _ i.2,a x i.1]

omit [FiniteDimensional ℝ E] in
theorem carry_out (a : ChartFields V Y e) (b : Agrees Y W U) (s : U ⊆ e.target) :
    Carries W V e.symm U := by
  intro z i
  refine ⟨(h.inverse z (s i)).mdifferentiableAt (by simp),fun α j =>
    ⟨fun l => α (.inl l),?_,?_⟩⟩
  · rw [Fintype.sum_sum_type] at j
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans j
  simp [Fintype.sum_sum_type,(b z i).1,(b z i).2,map_sum,map_smul,h.inverse_push a (s i)]

end DensityChart
end
end LiYau.VectorForm
