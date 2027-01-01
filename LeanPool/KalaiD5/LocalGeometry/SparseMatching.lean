/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.DisjointFacets
public import LeanPool.KalaiD5.LocalGeometry.SmallFacets
public import LeanPool.KalaiD5.LocalGeometry.SparseFacets

/-!
# The matching bound at the twenty-edge floor: two disjoint-facet pairs coincide, and `r = 8`

Hypotheses (SP) are those of `SparseFacets.lean`: `X` is a polytope of dimension `4` with eight
vertices, at most twenty edges and every facet with at most five vertices. With `r` the number of
facets, `#T = 2 r - 14` tetrahedral and `#Z = 10 - r` bipyramidal facets
(`natCard_facetKinds_of_sparse`), `8 ≤ r ≤ 10`.
* `eq_of_disjoint_facets_of_sparse` (a): two pairs of disjoint facets are the same pair. If they
  share a facet this is `eq_of_disjoint_of_disjoint`. Otherwise the four tetrahedra give
  `r ∈ {9, 10}`; at `r = 9` an apex of the only bipyramid `Z` has `Z^(w) = 1` against
  `T(w) = 2`, and at `r = 10` the two other tetrahedra have the same vertex set. Both contradict
  the vertex parity `even_natCard_tetrahedra_add_apices`.
* `not_disjoint_of_natCard_facets_eq_eight` (b) at `r = 8`: the only tetrahedra are the two
  disjoint facets, so `Z^(w)` is odd at each of the `8` vertices, but the two bipyramids have
  only `4` apices.

The cases `r = 9` and (b)-(d) beyond `r = 8` are treated in `SparseMatchingNine.lean`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

namespace PolytopeSet

variable {X : Set E}

/-- A finite set of faces cut out by a predicate `P`, with the count of the members satisfying a
further predicate `Q`. -/
private theorem exists_finset_card (hX : PolytopeSet X) (P : Face X → Prop) :
    ∃ s : Finset (Face X), (∀ G, G ∈ s ↔ P G) ∧
      ∀ (Q : Face X → Prop) [DecidablePred Q] (R : Face X → Prop),
        (∀ G, R G ↔ P G ∧ Q G) → Nat.card {G : Face X // R G} = (s.filter Q).card := by
  classical
  have := hX.finite_face
  refine ⟨(Set.toFinite {G : Face X | P G}).toFinset, fun G ↦ by simp, fun Q _ R hR ↦ ?_⟩
  have h : {G : Face X | R G} = ↑((Set.toFinite {G : Face X | P G}).toFinset.filter Q) := by
    ext G
    simp [hR]
  rw [← Set.ncard_coe_finset, ← h, ← Nat.card_coe_set_eq]
  rfl

/-- The number of members of a finset of faces is the `Nat.card` of its predicate. -/
private theorem natCard_eq_card (hX : PolytopeSet X) (P : Face X → Prop) {s : Finset (Face X)}
    (hs : ∀ G, G ∈ s ↔ P G) : Nat.card {G : Face X // P G} = s.card := by
  classical
  have := hX.finite_face
  have h : {G : Face X | P G} = ↑s := by
    ext G
    simp [hs]
  rw [← Set.ncard_coe_finset, ← h, ← Nat.card_coe_set_eq]
  rfl

/-- A face of rank `4` is nonempty. -/
private theorem nonempty_of_rank_four {G : Face X} (hG : G.rank = 4) : (G : Set E).Nonempty :=
  Face.nonempty_of_rank_eq_add_one G (k := 3) hG

/-- Two disjoint faces of rank `4` of a polytope with eight vertices: each vertex of `X` lies in
exactly one of them. -/
private theorem mem_iff_not_mem_of_disjoint (hX : PolytopeSet X)
    (hn8 : (V X).ncard = 8) {A B : Face X} (hA : A.rank = 4) (hB : B.rank = 4)
    (hAB : Disjoint (A : Set E) (B : Set E)) {w : E} (hw : w ∈ V X) :
    w ∈ (A : Set E) ↔ w ∉ (B : Set E) := by
  obtain ⟨-, -, hU⟩ := hX.ncard_extremePoints_eq_four_of_disjoint hn8 hA hB hAB
  have hw' : w ∈ V (A : Set E) ∪ V (B : Set E) := hU ▸ hw
  refine ⟨fun h hb ↦ Set.disjoint_left.1 hAB h hb, fun h ↦ ?_⟩
  rcases hw' with h' | h'
  · exact h'.1
  · exact absurd h'.1 h

/-- A face with five vertices and nine edges has an apex: a vertex of degree `3`. -/
private theorem exists_apex (hX : PolytopeSet X) {G : Face X} (hG : G.rank = 4)
    (h5 : (V (G : Set E)).ncard = 5) (h9 : Nat.card {K : Face (G : Set E) // K.rank = 2} = 9) :
    ∃ x ∈ V (G : Set E), Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ x ∈ (K : Set E)} = 3 := by
  obtain ⟨x, hx, y, hy, hxy, hn, -⟩ := hX.exists_apexPair_of_bipyramid h5 h9
  have := hX.apices_eq_pair_of_not_isEdge hG h5 h9 hx hy hxy hn
  have hxm : x ∈ {w ∈ V (G : Set E) |
      Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} := by
    rw [this]; simp
  exact ⟨x, hxm.1, hxm.2⟩

/-- A face with five vertices and nine edges has exactly two apices. -/
private theorem ncard_apices_eq_two (hX : PolytopeSet X) {G : Face X} (hG : G.rank = 4)
    (h5 : (V (G : Set E)).ncard = 5) (h9 : Nat.card {K : Face (G : Set E) // K.rank = 2} = 9) :
    {w ∈ V (G : Set E) |
      Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3}.ncard = 2 := by
  obtain ⟨x, hx, y, hy, hxy, hn, -⟩ := hX.exists_apexPair_of_bipyramid h5 h9
  rw [hX.apices_eq_pair_of_not_isEdge hG h5 h9 hx hy hxy hn, Set.ncard_pair hxy]

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (hn8 : (V X).ncard = 8) (h20 : Nat.card {K : Face X // K.rank = 2} ≤ 20)
  (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5)

include hX h4 hn8 h20 hcap

/-- Four distinct tetrahedral facets forming two disjoint pairs cannot exist in a sparse
four-polytope. -/
private theorem false_of_four_tetrahedra {A B C D : Face X} (hA : A.rank = 4) (hB : B.rank = 4)
    (hC : C.rank = 4) (hD : D.rank = 4) (hAB : Disjoint (A : Set E) (B : Set E))
    (hCD : Disjoint (C : Set E) (D : Set E)) (hCA : C ≠ A) (hCB : C ≠ B) (hDA : D ≠ A)
    (hDB : D ≠ B) : False := by
  classical
  obtain ⟨-, hZ, hT⟩ := natCard_facetKinds_of_sparse hX h4 hn8 h20 hcap
  have hle := natCard_facets_le_ten_of_sparse hX h4 hn8 h20 hcap
  have hge := eight_le_natCard_facets_of_sparse hX h4 hn8 h20 hcap
  have he : facetSurplus X = (Nat.card {G : Face X // G.rank = 4} : ℤ) - 5 := rfl
  obtain ⟨hA4, hB4, -⟩ := hX.ncard_extremePoints_eq_four_of_disjoint hn8 hA hB hAB
  obtain ⟨hC4, hD4, -⟩ := hX.ncard_extremePoints_eq_four_of_disjoint hn8 hC hD hCD
  have hAB' : A ≠ B := fun h ↦ by
    subst h
    obtain ⟨x, hx⟩ := nonempty_of_rank_four hA
    exact Set.disjoint_left.1 hAB hx hx
  have hCD' : C ≠ D := fun h ↦ by
    subst h
    obtain ⟨x, hx⟩ := nonempty_of_rank_four hC
    exact Set.disjoint_left.1 hCD hx hx
  obtain ⟨Tf, hTf, hTc⟩ := exists_finset_card hX
    (fun G : Face X ↦ G.rank = 4 ∧ (V (G : Set E)).ncard = 4)
  obtain ⟨Zf, hZf, hZc⟩ := exists_finset_card hX
    (fun G : Face X ↦ G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9)
  have hTcard := natCard_eq_card hX _ hTf
  have hZcard := natCard_eq_card hX _ hZf
  rw [hZcard] at hZ
  rw [hTcard] at hT
  set four : Finset (Face X) := {A, B, C, D} with hfour
  have hsub : four ⊆ Tf := by
    intro G hG
    simp only [hfour, Finset.mem_insert, Finset.mem_singleton] at hG
    rw [hTf]
    rcases hG with rfl | rfl | rfl | rfl
    exacts [⟨hA, hA4⟩, ⟨hB, hB4⟩, ⟨hC, hC4⟩, ⟨hD, hD4⟩]
  have hfc : four.card = 4 := by
    simp [hfour, Finset.card_insert_of_notMem, hAB', hCD', hCA.symm, hCB.symm, hDA.symm,
      hDB.symm]
  have h4le := Finset.card_le_card hsub
  have hdiff : (Tf \ four).card = Tf.card - 4 := by
    rw [Finset.card_sdiff_of_subset hsub, hfc]
  -- the parity at a vertex, in terms of the tetrahedra other than `A, B, C, D`
  have hfoursum : ∀ w ∈ V X,
      ∑ G ∈ four, (if w ∈ (G : Set E) then 1 else 0 : ℕ) = 2 := by
    intro w hw
    have h1 := mem_iff_not_mem_of_disjoint hX hn8 hA hB hAB hw
    have h2 := mem_iff_not_mem_of_disjoint hX hn8 hC hD hCD hw
    rw [hfour, Finset.sum_insert (by simp [hAB', hCA.symm, hDA.symm]),
      Finset.sum_insert (by simp [hCB.symm, hDB.symm]),
      Finset.sum_insert (by simp [hCD']), Finset.sum_singleton]
    have hb : w ∈ (B : Set E) ↔ w ∉ (A : Set E) := by tauto
    have hd : w ∈ (D : Set E) ↔ w ∉ (C : Set E) := by tauto
    simp only [hb, hd]
    by_cases ha : w ∈ (A : Set E) <;> by_cases hc : w ∈ (C : Set E) <;> simp [ha, hc]
  have hpar : ∀ w ∈ V X, Even (∑ G ∈ Tf \ four, (if w ∈ (G : Set E) then 1 else 0 : ℕ) + 2 +
      Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3}) := by
    intro w hw
    have h := hX.even_natCard_tetrahedra_add_apices h4 hcap hw
    rw [hTc (fun G ↦ w ∈ (G : Set E)) _ (fun G ↦ by tauto), Finset.card_filter,
      ← Finset.sum_sdiff hsub, hfoursum w hw] at h
    exact h
  by_cases hr : Nat.card {G : Face X // G.rank = 4} = 9
  · -- `r = 9`: one bipyramid `Zb`, and no tetrahedra beyond `A, B, C, D`
    have hZ1 : Zf.card = 1 := by rw [he] at hZ; omega
    have hU : Tf \ four = ∅ := by
      rw [← Finset.card_eq_zero, hdiff]; rw [he] at hT; omega
    obtain ⟨Zb, hZb⟩ := Finset.card_eq_one.1 hZ1
    have hZbm : Zb ∈ Zf := by rw [hZb]; simp
    obtain ⟨hZb4, hZb5, hZb9⟩ := (hZf Zb).1 hZbm
    obtain ⟨x, hx, hx3⟩ := exists_apex hX hZb4 hZb5 hZb9
    have hxX : x ∈ V X := ((Set.ext_iff.1 Zb.isFaceOf.extremePoints_eq x).1 hx).2
    have h := hpar x hxX
    rw [hU, Finset.sum_empty,
      hZc (fun G ↦ x ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ x ∈ (K : Set E)} = 3) _
        (fun G ↦ by tauto), hZb,
      Finset.filter_true_of_mem (fun G hG ↦ by
        rw [Finset.mem_singleton] at hG
        subst hG
        exact ⟨hx.1, hx3⟩), Finset.card_singleton] at h
    exact absurd h (by decide)
  · -- `r = 10`: two further tetrahedra with the same vertex set
    have hr10 : Nat.card {G : Face X // G.rank = 4} = 10 := by omega
    have hZ0 : Zf = ∅ := by rw [← Finset.card_eq_zero]; rw [he, hr10] at hZ; omega
    have hU2 : (Tf \ four).card = 2 := by rw [hdiff]; rw [he, hr10] at hT; omega
    obtain ⟨T1, T2, hT12, hU⟩ := Finset.card_eq_two.1 hU2
    have hiff : ∀ w ∈ V X, w ∈ (T1 : Set E) ↔ w ∈ (T2 : Set E) := by
      intro w hw
      have h := hpar w hw
      rw [hU, Finset.sum_pair hT12,
        hZc (fun G ↦ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3) _
        (fun G ↦ by tauto), hZ0] at h
      simp only [Finset.filter_empty, Finset.card_empty, add_zero] at h
      by_cases h1 : w ∈ (T1 : Set E) <;> by_cases h2 : w ∈ (T2 : Set E)
      · exact iff_of_true h1 h2
      · norm_num [h1, h2] at h
        exact ((by decide : ¬ Even (3 : ℕ)) h).elim
      · norm_num [h1, h2] at h
        exact ((by decide : ¬ Even (3 : ℕ)) h).elim
      · exact iff_of_false h1 h2
    have hV : ∀ {S S' : Face X}, (∀ w ∈ V X, w ∈ (S : Set E) → w ∈ (S' : Set E)) →
        V (S : Set E) ⊆ V (S' : Set E) := fun {S S'} h w hw ↦ by
      have hw' := (Set.ext_iff.1 S.isFaceOf.extremePoints_eq w).1 hw
      exact (Set.ext_iff.1 S'.isFaceOf.extremePoints_eq w).2 ⟨h w hw'.2 hw'.1, hw'.2⟩
    exact hT12 (SetLike.coe_injective ((T1.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq
      (T2.isFaceOf.polytopeSet hX)
      (Set.Subset.antisymm (hV fun w hw ↦ (hiff w hw).1) (hV fun w hw ↦ (hiff w hw).2))))

/-- In a polytope `X` satisfying (SP), any two pairs
`{A, B}`, `{C, D}` of disjoint facets are equal. If they share a facet this is
`eq_of_disjoint_of_disjoint`; otherwise `r ∈ {9, 10}` and the vertex parity
`even_natCard_tetrahedra_add_apices` is contradicted (`false_of_four_tetrahedra`). -/
theorem eq_of_disjoint_facets_of_sparse {A B C D : Face X} (hA : A.rank = 4) (hB : B.rank = 4)
    (hC : C.rank = 4) (hD : D.rank = 4) (hAB : Disjoint (A : Set E) (B : Set E))
    (hCD : Disjoint (C : Set E) (D : Set E)) : (C = A ∧ D = B) ∨ (C = B ∧ D = A) := by
  by_cases hC' : C = A ∨ C = B
  · rcases hC' with rfl | rfl
    · exact Or.inl ⟨rfl, (hX.eq_of_disjoint_of_disjoint hn8 hC hB hD hAB hCD).symm⟩
    · exact Or.inr ⟨rfl, (hX.eq_of_disjoint_of_disjoint hn8 hC hA hD hAB.symm hCD).symm⟩
  by_cases hD' : D = A ∨ D = B
  · rcases hD' with rfl | rfl
    · exact Or.inr ⟨(hX.eq_of_disjoint_of_disjoint hn8 hD hB hC hAB hCD.symm).symm, rfl⟩
    · exact Or.inl ⟨(hX.eq_of_disjoint_of_disjoint hn8 hD hA hC hAB.symm hCD.symm).symm, rfl⟩
  exact (false_of_four_tetrahedra hX h4 hn8 h20 hcap hA hB hC hD hAB hCD (fun h ↦ hC' (Or.inl h))
    (fun h ↦ hC' (Or.inr h)) (fun h ↦ hD' (Or.inl h)) (fun h ↦ hD' (Or.inr h))).elim

/-- **The case `r = 8`**: in a polytope `X` satisfying (SP) with exactly
eight facets, no two facets are disjoint. The disjoint facets would be the only tetrahedra, so
`Z^(w)` is odd at each of the eight vertices (`even_natCard_tetrahedra_add_apices`), while the two
bipyramids have only four apices in all. -/
theorem not_disjoint_of_natCard_facets_eq_eight (h8 : Nat.card {G : Face X // G.rank = 4} = 8)
    {A B : Face X} (hA : A.rank = 4) (hB : B.rank = 4) : ¬ Disjoint (A : Set E) (B : Set E) := by
  classical
  intro hAB
  obtain ⟨-, hZ, hT⟩ := natCard_facetKinds_of_sparse hX h4 hn8 h20 hcap
  have he : facetSurplus X = (Nat.card {G : Face X // G.rank = 4} : ℤ) - 5 := rfl
  rw [he, h8] at hZ hT
  obtain ⟨hA4, hB4, -⟩ := hX.ncard_extremePoints_eq_four_of_disjoint hn8 hA hB hAB
  have hAB' : A ≠ B := fun h ↦ by
    subst h
    obtain ⟨x, hx⟩ := nonempty_of_rank_four hA
    exact Set.disjoint_left.1 hAB hx hx
  obtain ⟨Tf, hTf, hTc⟩ := exists_finset_card hX
    (fun G : Face X ↦ G.rank = 4 ∧ (V (G : Set E)).ncard = 4)
  obtain ⟨Zf, hZf, hZc⟩ := exists_finset_card hX
    (fun G : Face X ↦ G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9)
  rw [natCard_eq_card hX _ hZf] at hZ
  rw [natCard_eq_card hX _ hTf] at hT
  have hsub : ({A, B} : Finset (Face X)) ⊆ Tf := by
    intro G hG
    simp only [Finset.mem_insert, Finset.mem_singleton] at hG
    rw [hTf]
    rcases hG with rfl | rfl
    exacts [⟨hA, hA4⟩, ⟨hB, hB4⟩]
  have hTAB : Tf = {A, B} := (Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair hAB']; omega)).symm
  obtain ⟨Z1, Z2, hZ12, hZpair⟩ := Finset.card_eq_two.1 (by omega : Zf.card = 2)
  -- every vertex of `X` is an apex of `Z1` or of `Z2`
  have hcover : V X ⊆ {w ∈ V (Z1 : Set E) |
        Nat.card {K : Face (Z1 : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} ∪
      {w ∈ V (Z2 : Set E) |
        Nat.card {K : Face (Z2 : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} := by
    intro w hw
    have h := hX.even_natCard_tetrahedra_add_apices h4 hcap hw
    rw [hTc (fun G ↦ w ∈ (G : Set E)) _ (fun G ↦ by tauto), hTAB,
      Finset.card_filter, Finset.sum_pair hAB'] at h
    have hone := mem_iff_not_mem_of_disjoint hX hn8 hA hB hAB hw
    have hne : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} ≠ 0 := by
      intro h0
      rw [h0] at h
      by_cases ha : w ∈ (A : Set E) <;> simp_all
    rw [hZc (fun G ↦ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3) _
        (fun G ↦ by tauto)] at hne
    obtain ⟨G, hG⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter, hZpair] at hG
    obtain ⟨hGm, hGw, hG3⟩ := hG
    have hwG : w ∈ V (G : Set E) := (Set.ext_iff.1 G.isFaceOf.extremePoints_eq w).2 ⟨hGw, hw⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hGm
    rcases hGm with rfl | rfl
    · exact Or.inl ⟨hwG, hG3⟩
    · exact Or.inr ⟨hwG, hG3⟩
  have hZ1 := (hZf Z1).1 (by rw [hZpair]; simp)
  have hZ2 := (hZf Z2).1 (by rw [hZpair]; simp)
  have hn1 := ncard_apices_eq_two hX hZ1.1 hZ1.2.1 hZ1.2.2
  have hn2 := ncard_apices_eq_two hX hZ2.1 hZ2.2.1 hZ2.2.2
  have hfin : ({w ∈ V (Z1 : Set E) |
        Nat.card {K : Face (Z1 : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} ∪
      {w ∈ V (Z2 : Set E) |
        Nat.card {K : Face (Z2 : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3}).Finite :=
    (Set.finite_of_ncard_pos (by omega)).union (Set.finite_of_ncard_pos (by omega))
  have := Set.ncard_le_ncard hcover hfin
  have := Set.ncard_union_le {w ∈ V (Z1 : Set E) |
        Nat.card {K : Face (Z1 : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3}
    {w ∈ V (Z2 : Set E) |
        Nat.card {K : Face (Z2 : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3}
  omega

end PolytopeSet

end KalaiD5
