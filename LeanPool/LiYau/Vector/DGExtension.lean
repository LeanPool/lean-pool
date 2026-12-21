/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.FrameExtension

/-! # Global derivative bounds in the Euclidean extension for DG -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "J" => 𝓘(ℝ,E)
variable {V : ι → Field 𝓘(ℝ, E) E} {K : Set E}

omit [FiniteDimensional ℝ E] in
theorem bounded_derivatives_of_constant_off {f : E → E} (c : ContDiff ℝ ∞ f)
    (k : IsCompact K) (v : E) (e : ∀ x ∉ K, f x = v) (n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuousOn
    (c.continuous_iteratedFDeriv (m:=n) (by simp)).continuousOn
  refine ⟨max C ‖v‖,fun x => ?_⟩
  by_cases i : x ∈ K
  · exact (b x i).trans (le_max_left _ _)
  have h : f =ᶠ[𝓝 x] fun _ => v := by
    filter_upwards [k.isClosed.isOpen_compl.mem_nhds i] with y j
    exact e y j
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
  by_cases j : n = 0
  · subst n
    simp [iteratedFDeriv_zero_eq_comp]
  rw [iteratedFDeriv_const_of_ne j]
  simp

/-- Global bounds on every order of coordinate derivative of the generating fields. -/
def BoundedSystem (V : ι → Field J E) :=
  ∀ i n, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (coordinateWord V (.leaf i)) x‖ ≤ C

/-- A finite list of bracket fields with a uniform lower bound on its squared action on
covectors. -/
def UniformRank (V : ι → Field J E) :=
  ∃ (S : Finset (Word ι)) (c : ℝ), 0 < c ∧ ∀ x, ∀ l : E →L[ℝ] ℝ,
    c * ‖l‖^2 ≤ ∑ w ∈ S, (l (coordinateWord V w x))^2

theorem dg_extension {β : Type*} [Fintype ι] [Fintype β] (A : Accessible V) (D : β → E)
    (d : Submodule.span ℝ (range D) = ⊤) (o : E) {r : ℝ} (p : 0 < r)
    (h : ∀ x ∈ ball o (2 * r), BracketRank V x) :
    ∃ W : ι ⊕ β → Field J E, BoundedSystem W ∧ UniformRank W ∧ Accessible W ∧
      ∀ x ∈ closedBall o r, (∀ i, (W (.inl i)).val x = (V i).val x) ∧
        ∀ j, (W (.inr j)).val x = 0 := by
  obtain ⟨W,l,a,b,u⟩ := extend_rank V D d o p h
  refine ⟨W,?_,u,accessible_sum A D d l,a⟩
  intro i n
  have c : ContDiff ℝ ∞ (coordinateWord W (.leaf i)) :=
    contMDiff_vectorSpace_iff_contDiff.mp (W i).property
  apply bounded_derivatives_of_constant_off c (isCompact_closedBall o (3*r))
    (Sum.elim (fun _ => 0) D i) _ n
  intro x l
  have j := b x (fun y => l (ball_subset_closedBall y))
  cases i with
  | inl i => exact j.1 i
  | inr i => exact j.2 i

end
end LiYau.VectorForm
