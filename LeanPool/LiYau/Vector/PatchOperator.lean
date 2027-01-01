/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Caloric
public import LeanPool.LiYau.Vector.Subunit

/-! # Invariance under adjoining fields which vanish on a patch -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {V : ι → Field I X} {W : ι ⊕ β → Field I X} {U : Set X} {x : X}

/-- The extended fields agree with the original fields and vanish in new directions. -/
def Agrees (V : ι → Field I X) (W : ι ⊕ β → Field I X) (U : Set X) :=
  ∀ x ∈ U, (∀ i, (W (.inl i)).val x = (V i).val x) ∧ ∀ j, (W (.inr j)).val x = 0

namespace Agrees
variable [Fintype ι] [Fintype β] {A : ι → X → ℝ} {B : ι ⊕ β → X → ℝ}

theorem first (h : Agrees V W U) (i : x ∈ U) (f : X → ℝ) :
    ∑ j, |horizontal (W j) f x| = ∑ j, |horizontal (V j) f x| := by
  simp [Fintype.sum_sum_type,horizontal,(h x i).1,(h x i).2]

theorem speed (h : Agrees V W U) (i : x ∈ U) (v : TangentSpace I x) (r : ℝ) :
    SpeedLE W x v r ↔ SpeedLE V x v r := by
  simp [SpeedLE,Fintype.sum_sum_type,(h x i).1,(h x i).2]

theorem operator (h : Agrees V W U) (o : IsOpen U) (i : x ∈ U)
    (b : ∀ j, B (.inl j) x = A j x) (f : X → ℝ) :
    laplace W B f x = laplace V A f x := by
  have e (j : ι) : horizontal (W (.inl j)) f =ᶠ[𝓝 x] horizontal (V j) f := by
    filter_upwards [o.mem_nhds i] with y m
    simp [horizontal,(h y m).1]
  have g (j : ι) : horizontal (W (.inl j)) (horizontal (W (.inl j)) f) x =
      horizontal (V j) (horizontal (V j) f) x := by
    rw [horizontal_congr _ (e j)]
    simp [horizontal,(h x i).1]
  have z (j : β) (u : X → ℝ) : horizontal (W (.inr j)) u x = 0 := by
    simp [horizontal,(h x i).2]
  simp [laplace,Fintype.sum_sum_type,z,g,b,fun j => (e j).eq_of_nhds]

theorem caloric (h : Agrees V W U) (o : IsOpen U)
    (b : ∀ y ∈ U, ∀ j, B (.inl j) y = A j y)
    {D : Set (ℝ × X)} (k : ∀ z ∈ D, z.2 ∈ U) (u : ℝ → X → ℝ) :
    Caloric W B u D ↔ Caloric V A u D := by
  unfold Caloric
  refine forall_congr' fun z => forall_congr' fun i => ?_
  apply eventually_congr
  filter_upwards [(o.preimage continuous_snd).mem_nhds (show z ∈ Prod.snd ⁻¹' U from k z i)]
    with y hy
  rw [h.operator o hy (b _ hy)]

end Agrees
end
end LiYau.VectorForm
