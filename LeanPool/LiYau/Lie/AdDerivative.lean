/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdAction

/-! # Stability of locally attainable directions under infinitesimal adjoint action -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable {w u : E}

/-- Directions belonging to the span of arbitrarily short adjoint translates of the generating
fields. -/
def localDirections (V : ι → GroupLieAlgebra I X) : Submodule ℝ E where
  carrier := {w | ∀ r > 0, w ∈ Submodule.span ℝ (directions V r)}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' h k r p := Submodule.add_mem _ (h r p) (k r p)
  smul_mem' b _ h r p := Submodule.smul_mem _ b (h r p)

omit [LieGroup I ∞ X] in
theorem localDirections.basic (V : ι → GroupLieAlgebra I X) (i : ι) :
    tangentSpaceCastModel I (1:X) (V i) ∈ localDirections V := by
  intro r p
  apply Submodule.subset_span
  exact ⟨1,0,Travel.refl V 1,by simpa using p,i,by rw [← Ad_apply,Ad_one];rfl⟩

theorem localDirections.move (h : w ∈ localDirections V) (j : Travel V 1 x t)
    (p : 2 * t < r) : Ad I x w ∈ Submodule.span ℝ (directions V r) := by
  let S := Submodule.span ℝ (directions V r)
  have l : Submodule.span ℝ (directions V (r-2*t)) ≤ S.comap (Ad I x).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,s,k,q,i,rfl⟩
    change Ad I x (adjoint y (V i)) ∈ S
    apply Submodule.subset_span
    exact ⟨x*y,t+s,path_product j k,by linarith,i,by rw [← Ad_apply,Ad_mul,Ad_apply]⟩
  exact l (h _ (by linarith))

variable [FiniteDimensional ℝ E]
theorem localDirections.derive (h : w ∈ localDirections V) (j : γ 0 = 1)
    (k : ∀ᶠ t in 𝓝 0, Velocity V γ t a) (b : ∑ i, a i ^ 2 ≤ 1)
    (d : HasDerivAt (fun t => Ad I (γ t) w) u 0) : u ∈ localDirections V := by
  intro r p
  let S := Submodule.span ℝ (directions V r)
  apply S.isClosed_of_finiteDimensional.mem_of_tendsto d.tendsto_slope_zero_right
  filter_upwards [short_arc k b,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos p))] with t i l
  rw [j] at i
  rw [zero_add,j,Ad_one,ContinuousLinearMap.id_apply]
  exact S.smul_mem _ (S.sub_mem (localDirections.move h i (by linarith)) (h r p))

/-- Every subspace containing the horizontal directions and stable under
differentiating the adjoint action along constant subunit flows is full. -/
def AdGenerating (V : ι → GroupLieAlgebra I X) : Prop :=
  ∀ S : Submodule ℝ E, (∀ i, tangentSpaceCastModel I (1:X) (V i) ∈ S) →
    (∀ (w : E), w ∈ S → ∀ (γ : ℝ → X) (a : ι → ℝ), γ 0 = 1 →
      (∀ᶠ t in 𝓝 0, Velocity V γ t a) → (∑ i, a i ^ 2 ≤ 1) →
      ∀ u, HasDerivAt (fun t => Ad I (γ t) w) u 0 → u ∈ S) → S = ⊤

theorem AdGenerating.accessible [I.Boundaryless] [IsTopologicalGroup X]
    (h : AdGenerating V) : Accessible V := by
  have e :=
    h _ (localDirections.basic V) (fun _ m _ _ j k b _ d => localDirections.derive m j k b d)
  apply accessible_of_ad
  intro r p
  apply top_unique
  rw [← e]
  exact fun _ m => m r p

end Horizontal
end
end LiYau
