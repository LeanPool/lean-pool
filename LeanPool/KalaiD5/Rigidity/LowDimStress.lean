/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.DehnAlexandrov
public import LeanPool.KalaiD5.Rigidity.PolygonIsostatic

/-!
# Low-dimensional faces carry no stress

* `PolytopeSet.stressSpace_twoSkeleton_of_finrank_le_three`: for a polytope `X` with
  `dim X ≤ 3` and any apex choice, `S(B_X) = 0`. By cases on `dim X`: for `dim X = 0` (including
  `X = ∅`) the skeleton is empty; for `dim X = 1`, `X` is a segment and the skeleton is one bar
  with a nonzero row; `dim X = 2` is `stressSpace_twoSkeleton_of_finrank_eq_two`; `dim X = 3` is
  `dehn_alexandrov`.
* `Face.stressSpace_twoSkeleton_restrict_of_rank_le_four`: the face form, for a face `K` of a
  polytope `R` with `rank K ≤ 4` (`dim K ≤ 3`), with the induced apex choice `a.restrict K`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A framework with at most one bar, each with a nonzero row, carries no stress. -/
theorem stressSpace_eq_bot_of_subsingleton {B : Set (Sym2 E)} (hB : B.Subsingleton)
    (hrow : ∀ e ∈ B, barRow e ≠ 0) : stressSpace B = ⊥ := by
  have hsub : Subsingleton B := hB.coe_sort
  refine linearIndependent_iff_ker.1 ?_
  rcases isEmpty_or_nonempty B with hB0 | ⟨⟨e, he⟩⟩
  · exact linearIndependent_empty_type
  · have : Unique B := ⟨⟨⟨e, he⟩⟩, fun b => Subsingleton.elim _ _⟩
    exact linearIndependent_unique_iff.2 (hrow _ (default : B).2)

namespace PolytopeSet

variable {X : Set E}

/-- A polytope with `dim ≤ 0` has no edge: an edge is a face of rank `2`, and the rank of a face is
at most `dim X + 1`. -/
private theorem not_isEdge_of_finrank_eq_zero (hX : PolytopeSet X)
    (h0 : finrank ℝ (vectorSpan ℝ X) = 0) {x y : E} : ¬ IsEdge X x y := by
  rintro ⟨G, hG, -⟩
  have := Face.rank_le hX G
  omega

/-- A polytope with `dim ≤ 1` has no `2`-face. -/
private theorem rank_ne_three_of_finrank_le_one (hX : PolytopeSet X)
    (h1 : finrank ℝ (vectorSpan ℝ X) ≤ 1) (C : Face X) : C.rank ≠ 3 := by
  have := Face.rank_le hX C
  omega

/-- A polytope with `dim ≤ 1` has only edges among the bars of its two-skeleton. -/
private theorem isEdge_of_mem_twoSkeleton_of_finrank_le_one (hX : PolytopeSet X)
    (h1 : finrank ℝ (vectorSpan ℝ X) ≤ 1) {a : ApexChoice X} {e : Sym2 E}
    (he : e ∈ twoSkeleton X a) : ∃ x y, e = s(x, y) ∧ IsEdge X x y := by
  obtain ⟨x, y, rfl, h | ⟨C, hC, -⟩⟩ := he
  · exact ⟨x, y, rfl, h⟩
  · exact absurd hC (rank_ne_three_of_finrank_le_one hX h1 C)

/-- The case `dim X = 0` (and `X = ∅`): the two-skeleton is empty. -/
theorem twoSkeleton_eq_empty_of_finrank_eq_zero (hX : PolytopeSet X)
    (h0 : finrank ℝ (vectorSpan ℝ X) = 0) (a : ApexChoice X) : twoSkeleton X a = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun e he => ?_
  obtain ⟨x, y, -, hxy⟩ := isEdge_of_mem_twoSkeleton_of_finrank_le_one hX (by omega) he
  exact not_isEdge_of_finrank_eq_zero hX h0 hxy

/-- The case `dim X = 1`: `X` is a segment, and the two-skeleton has at most
one bar. -/
theorem twoSkeleton_subsingleton_of_finrank_eq_one (hX : PolytopeSet X)
    (h1 : finrank ℝ (vectorSpan ℝ X) = 1) (a : ApexChoice X) : (twoSkeleton X a).Subsingleton := by
  have hseg : ∀ {x y : E}, IsEdge X x y → segment ℝ x y = X := by
    rintro x y ⟨G, hG, hGs⟩
    have hx : x ∈ (G : Set E) := by rw [hGs]; exact left_mem_segment ℝ x y
    have hne : X.Nonempty := ⟨x, G.isFaceOf.isExtreme.subset hx⟩
    exact hGs ▸ (Face.coe_eq_iff_rank_eq hX hne G).2 (by omega)
  intro e he e' he'
  obtain ⟨x, y, rfl, hxy⟩ := isEdge_of_mem_twoSkeleton_of_finrank_le_one hX h1.le he
  obtain ⟨x', y', rfl, hxy'⟩ := isEdge_of_mem_twoSkeleton_of_finrank_le_one hX h1.le he'
  have hext : Set.extremePoints ℝ (segment ℝ x y) = Set.extremePoints ℝ (segment ℝ x' y') := by
    rw [hseg hxy, hseg hxy']
  rw [extremePoints_segment, extremePoints_segment] at hext
  rcases Set.pair_eq_pair_iff.1 hext with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

/-- **Low-dimensional polytopes carry no stress**: if
`dim X ≤ 3`, then `S(B_X) = 0` for every apex choice. -/
theorem stressSpace_twoSkeleton_of_finrank_le_three (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) ≤ 3) (a : ApexChoice X) :
    stressSpace (twoSkeleton X a) = ⊥ := by
  have hcases : finrank ℝ (vectorSpan ℝ X) = 0 ∨ finrank ℝ (vectorSpan ℝ X) = 1 ∨
      finrank ℝ (vectorSpan ℝ X) = 2 ∨ finrank ℝ (vectorSpan ℝ X) = 3 := by omega
  rcases hcases with h | h | h | h
  · rw [twoSkeleton_eq_empty_of_finrank_eq_zero hX h a]
    exact stressSpace_eq_bot_of_subsingleton subsingleton_empty (by simp)
  · refine stressSpace_eq_bot_of_subsingleton (twoSkeleton_subsingleton_of_finrank_eq_one hX h a) ?_
    intro e he
    obtain ⟨x, y, rfl, hxy⟩ := isEdge_of_mem_twoSkeleton_of_finrank_le_one hX h.le he
    have hne := (isEdge_iff_isFaceOf_segment.1 hxy).1
    intro h0
    have := congrArg (fun f => f x) h0
    simp only [barRow_mk, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero] at this
    exact hne (sub_eq_zero.1 this)
  · exact stressSpace_twoSkeleton_of_finrank_eq_two hX h a
  · exact dehn_alexandrov hX h a

end PolytopeSet

namespace Face

/-- **Low-dimensional faces carry no stress** (the low-dimensional stress-freeness lemma, face
form): for a face `K` of a polytope `R` with `dim K ≤ 3` (`rank K ≤ 4`), the triangulated
two-skeleton of `K` with the induced apex choice carries no stress. -/
theorem stressSpace_twoSkeleton_restrict_of_rank_le_four {R : Set E} (hR : PolytopeSet R)
    (a : ApexChoice R) (K : Face R) (hK : K.rank ≤ 4) :
    stressSpace (twoSkeleton (K : Set E) (a.restrict K)) = ⊥ := by
  refine (K.isFaceOf.polytopeSet hR).stressSpace_twoSkeleton_of_finrank_le_three ?_ _
  change finrank ℝ (vectorSpan ℝ (K : Set E)) ≤ 3
  rcases (K : Set E).eq_empty_or_nonempty with h | h
  · have hbot : vectorSpan ℝ (K : Set E) = ⊥ := by rw [h, vectorSpan_empty]
    rw [hbot, finrank_bot]
    omega
  · have := Face.rank_eq_finrank_vectorSpan_add_one K h
    omega

end Face

end KalaiD5
