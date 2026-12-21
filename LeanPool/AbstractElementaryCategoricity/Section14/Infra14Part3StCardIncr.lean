/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:319-327
- step: At a limit their sizes are the same cardinal sum of the initial piece and the previously
  added disjoint pieces.
- excerpt: The variable pieces have equal sizes on the two sides and at all growing labels. This is
  immediate initially and at successors, where the same additional cardinal χ is used everywhere.
  At a limit their sizes are the same cardinal sum of the initial piece and the previously added
  disjoint pieces.

Two well-ordered families of sets whose new parts P_i \ ⋃_{j<i} P_j have equal sizes have unions of
equal size (aec.tex 5282).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A union over a well-order is the disjoint union of the new parts. -/
theorem iUnion_eq_iUnion_new143 {I : Type u} [LinearOrder I] [WellFoundedLT I] {α : Type u}
    (P : I → Set α) : ⋃ i, P i = ⋃ i, (P i \ ⋃ (j) (_ : j < i), P j) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_sdiff, not_exists]
  constructor
  · rintro ⟨i, hi⟩
    have hne : {i | x ∈ P i}.Nonempty := ⟨i, hi⟩
    obtain ⟨i₀, hi₀, hmin⟩ := wellFounded_lt.has_min _ hne
    exact ⟨i₀, hi₀, fun j hj hx => hmin j hx hj⟩
  · rintro ⟨i, hi, -⟩
    exact ⟨i, hi⟩

/-- The new parts of a family over a linear order are pairwise disjoint. -/
theorem pairwise_disjoint_new143 {I : Type u} [LinearOrder I] {α : Type u} (P : I → Set α) :
    Pairwise (Function.onFun Disjoint fun i => P i \ ⋃ (j) (_ : j < i), P j) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.2 fun x hx hy =>
      hy.2 (Set.mem_iUnion₂.2 ⟨i, h, hx.1⟩)
  · exact Set.disjoint_left.2 fun x hx hy =>
      hx.2 (Set.mem_iUnion₂.2 ⟨j, h, hy.1⟩)

theorem infra_14_3_st_card_incr {I : Type u} [LinearOrder I] [WellFoundedLT I] {α β : Type u}
    (P : I → Set α) (P' : I → Set β)
    (hinc : ∀ i, #↥(P i \ ⋃ (j) (_ : j < i), P j) = #↥(P' i \ ⋃ (j) (_ : j < i), P' j)) :
    #↥(⋃ i, P i) = #↥(⋃ i, P' i) := by
  rw [iUnion_eq_iUnion_new143 P, iUnion_eq_iUnion_new143 P',
    mk_iUnion_eq_sum_mk (pairwise_disjoint_new143 P),
    mk_iUnion_eq_sum_mk (pairwise_disjoint_new143 P')]
  exact congrArg Cardinal.sum (funext hinc)

end
end AEC
