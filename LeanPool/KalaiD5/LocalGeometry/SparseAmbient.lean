/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullFacetBounds
public import LeanPool.KalaiD5.LocalGeometry.SparseMatchingNine

/-!
# The ambient clause: a sparse facet of a centred centrally symmetric five-polytope has eight ridges

Let `X` be a centred centrally symmetric full-dimensional polytope in a five-dimensional space with
at most `18` facets, and `F` a facet of `X` satisfying (SP) (eight vertices, at most twenty edges,
every ridge with at most five vertices). Then `F` has exactly eight facets.

* `CentralAt.natCard_facets_eq_eight_of_sparse`: `8 ≤ r ≤ 10` by the sparse-facet bounds, and if `r
  ≥ 9` there are `9`
  facets of `F`, no two of them disjoint (`exists_nine_facets_pairwise_inter_nonempty`, from the
  uniqueness `eq_of_disjoint_facets_of_sparse` of the disjoint pair and `r = 10`
  `natCard_facets_eq_ten_of_disjoint`). Read as ridges of `X` (`Face.ofFace`), they pairwise
  intersect, so `CentralAt.two_mul_card_add_one_le_natCard_facets` gives `f₄(X) ≥ 20`, against `18`.

`F` is not assumed full; the hypotheses `PolytopeSet (F : Set E)`
and `finrank ℝ (vectorSpan ℝ F) = 4` of (SP) are derived.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

namespace PolytopeSet

variable {X : Set E}

/-- A polytope `X` satisfying (SP) with at least nine facets has nine facets, no two of them
disjoint: all but one of the ten facets if there is a disjoint pair `{A, B}` (then `r = 10` and the
pair is unique), otherwise any nine. -/
theorem exists_nine_facets_pairwise_inter_nonempty (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hn8 : (V X).ncard = 8)
    (h20 : Nat.card {K : Face X // K.rank = 2} ≤ 20)
    (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5)
    (hr : 9 ≤ Nat.card {G : Face X // G.rank = 4}) :
    ∃ Y : Finset (Face X), Y.card = 9 ∧ (∀ R ∈ Y, R.rank = 4) ∧
      ∀ R ∈ Y, ∀ R' ∈ Y, ((R : Set E) ∩ (R' : Set E)).Nonempty := by
  classical
  have := hX.finite_face
  let T : Finset (Face X) := (Set.toFinite {G : Face X | G.rank = 4}).toFinset
  have hT : ∀ G, G ∈ T ↔ G.rank = 4 := fun G ↦ by simp [T]
  have hTcard : T.card = Nat.card {G : Face X // G.rank = 4} := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ by simp [hT])
  have hnd : ∀ R R' : Face X, ¬ Disjoint (R : Set E) (R' : Set E) →
      ((R : Set E) ∩ (R' : Set E)).Nonempty := fun R R' h ↦
    Set.not_disjoint_iff_nonempty_inter.1 h
  by_cases hd : ∃ A B : Face X, A.rank = 4 ∧ B.rank = 4 ∧ Disjoint (A : Set E) (B : Set E)
  · obtain ⟨A, B, hA, hB, hAB⟩ := hd
    have h10 := natCard_facets_eq_ten_of_disjoint hX h4 hn8 h20 hcap hA hB hAB
    have hAT : A ∈ T := (hT A).2 hA
    refine ⟨T.erase A, ?_, fun R hR ↦ (hT R).1 (Finset.mem_of_mem_erase hR), ?_⟩
    · rw [Finset.card_erase_of_mem hAT, hTcard, h10]
    · intro R hR R' hR'
      obtain ⟨hRA, hRT⟩ := Finset.mem_erase.1 hR
      obtain ⟨hRA', hRT'⟩ := Finset.mem_erase.1 hR'
      refine hnd R R' fun hdisj ↦ ?_
      rcases eq_of_disjoint_facets_of_sparse hX h4 hn8 h20 hcap hA hB ((hT R).1 hRT)
        ((hT R').1 hRT') hAB hdisj with ⟨h, -⟩ | ⟨-, h⟩
      · exact hRA h
      · exact hRA' h
  · push Not at hd
    obtain ⟨Y, hYT, hYc⟩ := Finset.exists_subset_card_eq (s := T) (n := 9) (by omega)
    exact ⟨Y, hYc, fun R hR ↦ (hT R).1 (hYT hR), fun R hR R' hR' ↦
      hnd R R' (hd R R' ((hT R).1 (hYT hR)) ((hT R').1 (hYT hR')))⟩

end PolytopeSet

/-- **The ambient clause**: let `X` be a centred centrally symmetric
full-dimensional polytope in a five-dimensional space with at most `18` facets, and `F` a facet of
`X` such that `F` satisfies (SP) (eight vertices, at most twenty edges, every facet of `F` with at
most five vertices). Then `F` has exactly eight facets. `F` need not be full. -/
theorem CentralAt.natCard_facets_eq_eight_of_sparse {X : Set E} (hX : PolytopeSet X)
    (hc : CentralAt 0 X) (hfull : FullDim X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) (hn8 : (V (F : Set E)).ncard = 8)
    (h20 : Nat.card {K : Face (F : Set E) // K.rank = 2} ≤ 20)
    (hcap : ∀ G : Face (F : Set E), G.rank = 4 → (V (G : Set E)).ncard ≤ 5)
    (h18 : Nat.card {G : Face X // G.rank = 5} ≤ 18) :
    Nat.card {G : Face (F : Set E) // G.rank = 4} = 8 := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have hlo := hFp.eight_le_natCard_facets_of_sparse h4 hn8 h20 hcap
  have hhi := hFp.natCard_facets_le_ten_of_sparse h4 hn8 h20 hcap
  by_contra hne
  obtain ⟨Y, hYc, hY4, hYY⟩ := hFp.exists_nine_facets_pairwise_inter_nonempty h4 hn8 h20 hcap
    (by omega)
  have key := hc.two_mul_card_add_one_le_natCard_facets hX hfull (by omega)
    (hF.trans h5.symm) (Y.image F.ofFace) ?_ ?_
  · rw [Finset.card_image_of_injective Y (Face.ofFace_injective F), hYc, h5] at key
    omega
  · intro R hR
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hR
    exact ⟨by rw [Face.rank_ofFace, hY4 G hG, h5], G.isFaceOf.isExtreme.subset⟩
  · intro R hR R' hR'
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hR'
    exact hYY G hG G' hG'

end KalaiD5
