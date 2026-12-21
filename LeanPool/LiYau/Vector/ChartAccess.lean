/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartTravel
public import LeanPool.LiYau.Vector.DGExtension

/-! # Accessibility and uniform bounds for the extension of a local chart -/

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
variable [Fintype ι] [Fintype β] [PreconnectedSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X]
namespace DensityChart
variable (h : DensityChart I μ ν e ρ)
include h

theorem extension_access (a : ChartFields V Y e) (A : Accessible V)
    (D : β → E) (d : Submodule.span ℝ (range D) = ⊤)
    {T : Set E} (o : IsOpen U) (t : IsOpen T) (s : U ⊆ e.target)
    (l : ∀ z, z ∈ U ∨ z ∈ T)
    (b : ∀ z ∈ U, ∀ i, (W (.inl i)).val z = (Y i).val z)
    (g : ∀ z ∈ T, ∀ j, coordinateWord W (.leaf (.inr j)) z = D j) :
    Accessible W := by
  intro z r p
  rcases l z with i|i
  · have j := s i
    have m : e.symm z ∈ e.source ∩ e ⁻¹' U :=
      ⟨e.map_target j,show e (e.symm z) ∈ U by rwa [e.right_inv j]⟩
    have k := (h.carry_in a b).short A (e.continuousOn.isOpen_inter_preimage e.open_source o) m p
    rw [e.right_inv j] at k
    filter_upwards [e.open_target.mem_nhds j,
      (e.continuousAt_symm j).eventually k] with w u v
    rwa [e.right_inv u] at v
  have k : Carries (constantFrame D) W id T := by
    intro w u
    refine ⟨mdifferentiableAt_id,fun α q =>
      ⟨Sum.elim (fun _ => 0) α,by simpa [Fintype.sum_sum_type] using q,?_⟩⟩
    have y (j : β) : (W (.inr j)).val w = (constantFrame D j).val w := g w u j
    simp [Fintype.sum_sum_type,y,mfderiv_id]
  exact k.short (constantFrame_accessible D d) t i p

theorem extension (a : ChartFields V Y e) (A : Accessible V) (b : ∀ y, BracketRank V y)
    (D : β → E) (d : Submodule.span ℝ (range D) = ⊤) {r : ℝ} (p : 0 < r)
    (s : ball z (2 * r) ⊆ e.target) :
    ∃ W : ι ⊕ β → Field J E, BoundedSystem W ∧ UniformRank W ∧ Accessible W ∧
      Agrees Y W (ball z r) := by
  have m (y) (i : y ∈ ball z (2*r)) : BracketRank Y y := by
    have k := h.rank a (e.map_target (s i)) (b _)
    rwa [e.right_inv (s i)] at k
  obtain ⟨W,c,g,l,f,u⟩ := extend_overlap Y D d z p m
  refine ⟨W,?_,u,h.extension_access a A D d isOpen_ball
    isClosed_closedBall.isOpen_compl s ?_ c g,fun y i => l y (ball_subset_closedBall i)⟩
  · intro j n
    have q : ContDiff ℝ ∞ (coordinateWord W (.leaf j)) :=
      contMDiff_vectorSpace_iff_contDiff.mp (W j).property
    apply bounded_derivatives_of_constant_off q (isCompact_closedBall z (3*r))
      (Sum.elim (fun _ => 0) D j) _ n
    intro y i
    have k := f y (fun w => i (ball_subset_closedBall w))
    cases j with
    | inl j => exact k.1 j
    | inr j => exact k.2 j
  intro y
  simp only [mem_ball,mem_compl_iff,mem_closedBall,not_le]
  by_cases i : dist y z < 2*r
  · exact Or.inl i
  exact Or.inr (by linarith)

end DensityChart
end
end LiYau.VectorForm
