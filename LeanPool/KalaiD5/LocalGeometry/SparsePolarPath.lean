/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SparsePolarFacets

/-!
# The nonedge path of a four-polytope with seven vertices and eighteen edges

Let `X` be a polytope of dimension `4` with seven vertices and eighteen edges satisfying (TZ):
every facet has four vertices (kind T) or five vertices and nine edges (kind Z). Then
`exists_path_nonEdges_of_seven_eighteen`: there are distinct vertices `a, p, q, b` such that the
nonedges of `X` are exactly `{a, p}`, `{p, q}`, `{q, b}`.

Route. `X` has `7² - 7 - 2 · 18 = 6` ordered nonedges (`ncard_nonEdges_add`), that is three
nonedges.
* Step 1 (`exists_nonEdges_ne_of_seven_eighteen`): some vertex has two non-neighbours. Otherwise
  some vertex `c` has none (six ordered nonedges cannot start at all seven vertices), and a facet
  `R` misses `c` (`exists_facet_notMem`). An ordered nonedge has both ends in `V(R)`, which happens
  for none of them if `R` is a tetrahedron (`isEdge_of_ncard_extremePoints_eq`) and for two if `R`
  has kind Z (`ncard_nonEdges_add` for `R`), or an end in the set `O` of the `7 - f₀(R) - 1`
  vertices outside `R ∪ {c}`; an end in `O` determines the other end. So
  `6 ≤ 2 [Z] + 2 (6 - f₀(R)) = 4`.
* A vertex `q` with two non-neighbours `x, y` has degree four and is adjacent to every other
  vertex (`natCard_edges_mem_eq_four_of_nonEdges`).
* Step 3 (`isEdge_of_nonEdges_of_seven_eighteen`): `x` and `y` are adjacent. Otherwise `q, x, y`
  have degree four and lie in four facets each (`natCard_facets_mem_eq_four_of_degree_four`); a
  facet contains at most one of them, or two if it has kind Z (`exists_apexPair_of_bipyramid`), so
  `12 ≤ f₃ + ζ = 11` (`natCard_facets_add_natCard_bipyramids_eq_eleven`).
* Step 2: the third nonedge avoids `q`, and does not lie in `N(q)`, which is pairwise adjacent
  (`isEdge_of_isEdge_of_degree_four`); so it meets `{x, y}`, in exactly one point by Step 3.
* Step 4 (`exists_path_of_third_nonEdge`): the labelling.
-/

@[expose] public section

open Set Module

namespace KalaiD5.PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- A vertex of `X` lying in a face `G` is a vertex of `G`. -/
private theorem mem_extremePoints_face_of_mem (G : Face X) {v : E} (hv : v ∈ extremePoints ℝ X)
    (hvG : v ∈ (G : Set E)) : v ∈ extremePoints ℝ (G : Set E) := by
  have hV : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [hV]
  exact ⟨hvG, hv⟩

/-- The ordered nonedges of a polytope form a finite set. -/
private theorem finite_nonEdges (hX : PolytopeSet X) :
    (nonEdges X (extremePoints ℝ X)).Finite :=
  (hX.extremePoints_finite.prod hX.extremePoints_finite).subset fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- Nonedges are symmetric. -/
private theorem swap_mem_nonEdges {S : Set E} {u w : E} (h : (u, w) ∈ nonEdges X S) :
    (w, u) ∈ nonEdges X S :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun h' ↦ h.2.2.2 h'.symm⟩

/-- With seven vertices and eighteen edges, `X` has `7² - 7 - 2 · 18 = 6` ordered nonedges
(`ncard_nonEdges_add`). -/
private theorem ncard_nonEdges_eq_six (hX : PolytopeSet X) (h7 : (extremePoints ℝ X).ncard = 7)
    (h18 : Nat.card {K : Face X // K.rank = 2} = 18) :
    (nonEdges X (extremePoints ℝ X)).ncard = 6 := by
  have := hX.ncard_nonEdges_add
  rw [h7, h18] at this
  omega

/-- In a four-polytope with seven vertices, a vertex `v` with two non-neighbours `x ≠ y` has degree
four and is adjacent to every vertex other than `v, x, y`: its neighbours lie among those four
vertices, and it has at least four of them (`finrank_le_natCard_edges_mem`). -/
private theorem natCard_edges_mem_eq_four_of_nonEdges (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7) {v x y : E}
    (hx : (v, x) ∈ nonEdges X (extremePoints ℝ X)) (hy : (v, y) ∈ nonEdges X (extremePoints ℝ X))
    (hxy : x ≠ y) :
    Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} = 4 ∧
      ∀ w ∈ extremePoints ℝ X, w ≠ v → w ≠ x → w ≠ y → IsEdge X v w := by
  have hv : v ∈ extremePoints ℝ X := hx.1
  set T : Set E := extremePoints ℝ X \ {v, x, y} with hT
  have hsub : {w | IsEdge X v w} ⊆ T := by
    intro w hw
    refine ⟨IsEdge.mem_extremePoints_right hw, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h ↦ (isEdge_iff_isFaceOf_segment.1 hw).1 h.symm, fun h ↦ hx.2.2.2 ?_,
      fun h ↦ hy.2.2.2 ?_⟩
    · rw [← h]
      exact hw
    · rw [← h]
      exact hw
  have hvxy : ({v, x, y} : Set E).ncard = 3 :=
    ncard_eq_three.2 ⟨v, x, y, hx.2.2.1, hy.2.2.1, hxy, rfl⟩
  have hT4 : T.ncard = 4 := by
    rw [hT, ncard_sdiff (insert_subset hv (insert_subset hx.2.1 (singleton_subset_iff.2 hy.2.1))),
      h7, hvxy]
  have hTfin : T.Finite := hX.extremePoints_finite.subset sdiff_subset
  have hdeg := hX.natCard_edges_mem_eq_ncard_isEdge hv
  have hge := hX.finrank_le_natCard_edges_mem hv
  rw [h4] at hge
  have hle := ncard_le_ncard hsub hTfin
  have heq : {w | IsEdge X v w} = T := eq_of_subset_of_ncard_le hsub (by omega) hTfin
  refine ⟨by omega, fun w hw hwv hwx hwy ↦ ?_⟩
  have hwT : w ∈ T := ⟨hw, by simp [hwv, hwx, hwy]⟩
  rw [← heq] at hwT
  exact hwT

/-- **Step 1**: under (TZ), with `f₀ = 7` and `f₁ = 18`, some
vertex `q` has two distinct non-neighbours `x, y`. Otherwise an end of an ordered nonedge
determines the other end. Six ordered nonedges cannot start at all seven vertices, so some vertex
`c` has no non-neighbour; take a facet `R` missing `c` (`exists_facet_notMem`) and let `O` be the
set of the `7 - f₀(R) - 1` vertices outside `R ∪ {c}`. An ordered nonedge lies in `V(R)`, at most
`2 [R has kind Z]` of them (a tetrahedron has no nonedge, `isEdge_of_ncard_extremePoints_eq`; a
facet with five vertices and nine edges has `5² - 5 - 2 · 9 = 2` ordered ones,
`ncard_nonEdges_add`), or starts or ends in `O`, at most `|O|` each. So
`6 ≤ 2 [Z] + 2 (6 - f₀(R)) = 4`. -/
private theorem exists_nonEdges_ne_of_seven_eighteen (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h18 : Nat.card {K : Face X // K.rank = 2} = 18)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} =
      9)) :
    ∃ q x y : E, (q, x) ∈ nonEdges X (extremePoints ℝ X) ∧
      (q, y) ∈ nonEdges X (extremePoints ℝ X) ∧ x ≠ y := by
  set N := nonEdges X (extremePoints ℝ X) with hNdef
  have hN6 : N.ncard = 6 := ncard_nonEdges_eq_six hX h7 h18
  have hNfin : N.Finite := finite_nonEdges hX
  by_contra hcon
  push Not at hcon
  -- a vertex `c` without non-neighbours
  obtain ⟨c, hc, hcN⟩ : ∃ c ∈ extremePoints ℝ X, ∀ w, (c, w) ∉ N := by
    by_contra h
    push Not at h
    have hsub : extremePoints ℝ X ⊆ Prod.fst '' N := fun v hv ↦ by
      obtain ⟨w, hw⟩ := h v hv
      exact ⟨(v, w), hw, rfl⟩
    have := (ncard_le_ncard hsub (hNfin.image _)).trans (ncard_image_le hNfin)
    omega
  obtain ⟨R, hR, hcR⟩ := hX.exists_facet_notMem hc
  rw [h4] at hR
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hVR : extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ X :=
    R.isFaceOf.extremePoints_eq
  -- the vertices outside `R ∪ {c}`
  set O : Set E := extremePoints ℝ X \ insert c (extremePoints ℝ (R : Set E)) with hOdef
  have hO : O.ncard + (extremePoints ℝ (R : Set E)).ncard + 1 = 7 := by
    have hsub : insert c (extremePoints ℝ (R : Set E)) ⊆ extremePoints ℝ X :=
      insert_subset hc (hVR ▸ inter_subset_right)
    have hc' : c ∉ extremePoints ℝ (R : Set E) := fun h ↦ hcR (extremePoints_subset h)
    have h1 := ncard_sdiff hsub (hRp.extremePoints_finite.insert c)
    have h2 := ncard_le_ncard hsub hX.extremePoints_finite
    rw [ncard_insert_of_notMem hc' hRp.extremePoints_finite, h7, ← hOdef] at h1
    rw [ncard_insert_of_notMem hc' hRp.extremePoints_finite, h7] at h2
    omega
  have hOfin : O.Finite := hX.extremePoints_finite.subset sdiff_subset
  -- ordered nonedges starting, or ending, in `O`
  set A : Set (E × E) := {p ∈ N | p.1 ∈ O} with hA
  set B : Set (E × E) := {p ∈ N | p.2 ∈ O} with hB
  have hAO : A.ncard ≤ O.ncard := by
    refine ncard_le_ncard_of_injOn Prod.fst (fun p hp ↦ hp.2) ?_ hOfin
    rintro ⟨u, w⟩ hp ⟨u', w'⟩ hp' (h : u = u')
    subst h
    rw [hcon u w w' hp.1 hp'.1]
  have hBO : B.ncard ≤ O.ncard := by
    refine ncard_le_ncard_of_injOn Prod.snd (fun p hp ↦ hp.2) ?_ hOfin
    rintro ⟨u, w⟩ hp ⟨u', w'⟩ hp' (h : w = w')
    subst h
    rw [hcon w u u' (swap_mem_nonEdges hp.1) (swap_mem_nonEdges hp'.1)]
  -- every ordered nonedge lies in `V(R)`, or starts or ends in `O`
  have hcover : N ⊆ nonEdges X (extremePoints ℝ (R : Set E)) ∪ A ∪ B := by
    rintro ⟨u, w⟩ hp
    have huc : u ≠ c := by
      rintro rfl
      exact hcN w hp
    have hwc : w ≠ c := by
      rintro rfl
      exact hcN u (swap_mem_nonEdges hp)
    by_cases hu : u ∈ O
    · exact Or.inl (Or.inr ⟨hp, hu⟩)
    by_cases hw : w ∈ O
    · exact Or.inr ⟨hp, hw⟩
    have huR : u ∈ insert c (extremePoints ℝ (R : Set E)) :=
      Classical.byContradiction fun h ↦ hu ⟨hp.1, h⟩
    have hwR : w ∈ insert c (extremePoints ℝ (R : Set E)) :=
      Classical.byContradiction fun h ↦ hw ⟨hp.2.1, h⟩
    exact Or.inl (Or.inl ⟨huR.resolve_left huc, hwR.resolve_left hwc, hp.2.2.1, hp.2.2.2⟩)
  have hRfin : (nonEdges X (extremePoints ℝ (R : Set E))).Finite :=
    (hRp.extremePoints_finite.prod hRp.extremePoints_finite).subset fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hle := ncard_le_ncard hcover ((hRfin.union (hNfin.subset (sep_subset _ _))).union
    (hNfin.subset (sep_subset _ _)))
  have hu1 := ncard_union_le (nonEdges X (extremePoints ℝ (R : Set E)) ∪ A) B
  have hu2 := ncard_union_le (nonEdges X (extremePoints ℝ (R : Set E))) A
  -- the ordered nonedges inside `R`: none for kind T, two for kind Z
  have hin : (nonEdges X (extremePoints ℝ (R : Set E))).ncard + 8 ≤
      2 * (extremePoints ℝ (R : Set E)).ncard := by
    rcases hTZ R hR with h | ⟨h5, h9⟩
    · have h3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
        Face.finrank_vectorSpan_of_rank_eq_add_one R hR
      have hempty : nonEdges X (extremePoints ℝ (R : Set E)) = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun p hp ↦ hp.2.2.2 ?_
        exact (isEdge_face_iff R (extremePoints_subset hp.1) (extremePoints_subset hp.2.1)).1
          (hRp.isEdge_of_ncard_extremePoints_eq (by rw [h, h3]) hp.1 hp.2.1 hp.2.2.1)
      rw [hempty, ncard_empty, h]
    · have hcount := hRp.ncard_nonEdges_add
      rw [nonEdges_face R, h5, h9] at hcount
      omega
  omega

/-- **Step 3**: under (TZ), with `f₀ = 7` and `f₁ = 18`, the two
non-neighbours `x, y` of a vertex `q` are adjacent. Otherwise `q, x, y` are pairwise nonadjacent,
so each has degree four and lies in four facets (`natCard_facets_mem_eq_four_of_degree_four`). A
facet of kind T contains at most one of them, as its vertices are pairwise adjacent, and a facet of
kind Z at most two, as it has only one nonedge (`exists_apexPair_of_bipyramid`). Counting the
incidences, `12 ≤ f₃ + ζ = 11` (`natCard_facets_add_natCard_bipyramids_eq_eleven`). -/
private theorem isEdge_of_nonEdges_of_seven_eighteen (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h18 : Nat.card {K : Face X // K.rank = 2} = 18)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    {q x y : E} (hx : (q, x) ∈ nonEdges X (extremePoints ℝ X))
    (hy : (q, y) ∈ nonEdges X (extremePoints ℝ X)) (hxy : x ≠ y) : IsEdge X x y := by
  classical
  by_contra hn
  have hxy' : (x, y) ∈ nonEdges X (extremePoints ℝ X) := ⟨hx.2.1, hy.2.1, hxy, hn⟩
  have dq := (natCard_edges_mem_eq_four_of_nonEdges hX h4 h7 hx hy hxy).1
  have dx := (natCard_edges_mem_eq_four_of_nonEdges hX h4 h7 (swap_mem_nonEdges hx) hxy'
    hy.2.2.1).1
  have dy := (natCard_edges_mem_eq_four_of_nonEdges hX h4 h7 (swap_mem_nonEdges hy)
    (swap_mem_nonEdges hxy') hx.2.2.1).1
  have hqV : q ∈ extremePoints ℝ X := hx.1
  have hxV : x ∈ extremePoints ℝ X := hx.2.1
  have hyV : y ∈ extremePoints ℝ X := hy.2.1
  have kq := (natCard_facets_mem_eq_four_of_degree_four hX h4 hqV dq).1
  have kx := (natCard_facets_mem_eq_four_of_degree_four hX h4 hxV dx).1
  have ky := (natCard_facets_mem_eq_four_of_degree_four hX h4 hyV dy).1
  have := hX.finite_face
  have : Fintype {R : Face X // R.rank = 4} := Fintype.ofFinite _
  have hcnt : ∀ (P : Face X → Prop) [DecidablePred P],
      Nat.card {G : Face X // G.rank = 4 ∧ P G} =
        ∑ R : {R : Face X // R.rank = 4}, if P R then 1 else 0 := fun P _ ↦ by
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun G : Face X ↦ G.rank = 4) P),
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have h11 := natCard_facets_add_natCard_bipyramids_eq_eleven hX h4 hTZ h7 h18
  rw [hcnt, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib] at h11
  rw [hcnt] at kq kx ky
  -- each facet contains at most `1 + [kind Z]` of `q, x, y`
  have hle : ∀ R : {R : Face X // R.rank = 4},
      ((if q ∈ (R.val : Set E) then 1 else 0) + (if x ∈ (R.val : Set E) then 1 else 0) +
        (if y ∈ (R.val : Set E) then 1 else 0) : ℕ) ≤
      1 + if (extremePoints ℝ (R.val : Set E)).ncard = 5 ∧
        Nat.card {K : Face (R.val : Set E) // K.rank = 2} = 9 then 1 else 0 := by
    intro R
    have hRp : PolytopeSet (R.val : Set E) := R.val.isFaceOf.polytopeSet hX
    rcases hTZ R.val R.property with h | ⟨h5, h9⟩
    · -- kind T: the vertices of `R` are pairwise adjacent
      have h3 : finrank ℝ (vectorSpan ℝ (R.val : Set E)) = 3 :=
        Face.finrank_vectorSpan_of_rank_eq_add_one R.val R.property
      have key : ∀ u w : E, (u, w) ∈ nonEdges X (extremePoints ℝ X) →
          ¬ (u ∈ (R.val : Set E) ∧ w ∈ (R.val : Set E)) := fun u w huw ⟨huR, hwR⟩ ↦
        huw.2.2.2 ((isEdge_face_iff R.val huR hwR).1 (hRp.isEdge_of_ncard_extremePoints_eq
          (by rw [h, h3]) (mem_extremePoints_face_of_mem R.val huw.1 huR)
          (mem_extremePoints_face_of_mem R.val huw.2.1 hwR) huw.2.2.1))
      have hne : (if (extremePoints ℝ (R.val : Set E)).ncard = 5 ∧
          Nat.card {K : Face (R.val : Set E) // K.rank = 2} = 9 then 1 else 0) = 0 := by simp [h]
      rw [hne]
      by_cases hqR : q ∈ (R.val : Set E) <;> by_cases hxR : x ∈ (R.val : Set E) <;>
        by_cases hyR : y ∈ (R.val : Set E) <;> simp only [hqR, hxR, hyR, ↓reduceIte] <;>
        first
        | omega
        | exact (key q x hx ⟨hqR, hxR⟩).elim
        | exact (key q y hy ⟨hqR, hyR⟩).elim
        | exact (key x y hxy' ⟨hxR, hyR⟩).elim
    · -- kind Z: its only nonedge is the apex pair
      have hnot : ¬ (q ∈ (R.val : Set E) ∧ x ∈ (R.val : Set E) ∧ y ∈ (R.val : Set E)) := by
        rintro ⟨hqR, hxR, hyR⟩
        obtain ⟨x₀, -, y₀, -, -, -, huniq⟩ := exists_apexPair_of_bipyramid hX h5 h9
        have hq' := mem_extremePoints_face_of_mem R.val hx.1 hqR
        rcases huniq q hq' x (mem_extremePoints_face_of_mem R.val hx.2.1 hxR) hx.2.2.1
            hx.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases huniq q hq' y (mem_extremePoints_face_of_mem R.val hy.2.1 hyR) hy.2.2.1
            hy.2.2.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hxy (h2.trans h4.symm)
        · exact hx.2.2.1 (h3.trans h2.symm)
        · exact hx.2.2.1 (h3.trans h2.symm)
        · exact hxy (h2.trans h4.symm)
      have hZ : (if (extremePoints ℝ (R.val : Set E)).ncard = 5 ∧
          Nat.card {K : Face (R.val : Set E) // K.rank = 2} = 9 then 1 else 0) = 1 := by
        simp [h5, h9]
      rw [hZ]
      by_cases hqR : q ∈ (R.val : Set E) <;> by_cases hxR : x ∈ (R.val : Set E) <;>
        by_cases hyR : y ∈ (R.val : Set E) <;> simp only [hqR, hxR, hyR, ↓reduceIte] <;>
        first
        | omega
        | exact (hnot ⟨hqR, hxR, hyR⟩).elim
  have hsum := Finset.sum_le_sum fun R (_ : R ∈ Finset.univ) ↦ hle R
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h11] at hsum
  omega

/-- **Step 4**, the labelling: let `x, y` be the two
non-neighbours of a vertex `q` (adjacent to all other vertices), with `x, y` adjacent, and let the
ordered nonedges avoiding `q` be `(s, t)` and `(t, s)` with `s = x`. Then `a = t`, `p = x`, `q`,
`b = y` form the nonedge path. -/
private theorem exists_path_of_third_nonEdge {q x y s t : E}
    (hx : (q, x) ∈ nonEdges X (extremePoints ℝ X)) (hy : (q, y) ∈ nonEdges X (extremePoints ℝ X))
    (hxy : x ≠ y) (hexy : IsEdge X x y)
    (hNq : ∀ w ∈ extremePoints ℝ X, w ≠ q → w ≠ x → w ≠ y → IsEdge X q w)
    (hst : (s, t) ∈ nonEdges X (extremePoints ℝ X)) (htq : t ≠ q) (hsx : s = x)
    (hcl : ∀ u w, (u, w) ∈ nonEdges X (extremePoints ℝ X) → u ≠ q → w ≠ q →
      (u = s ∧ w = t) ∨ (u = t ∧ w = s)) :
    ∃ a p q b : E, a ∈ extremePoints ℝ X ∧ p ∈ extremePoints ℝ X ∧ q ∈ extremePoints ℝ X ∧
      b ∈ extremePoints ℝ X ∧ a ≠ p ∧ a ≠ q ∧ a ≠ b ∧ p ≠ q ∧ p ≠ b ∧ q ≠ b ∧
      ¬ IsEdge X a p ∧ ¬ IsEdge X p q ∧ ¬ IsEdge X q b ∧
      ∀ x ∈ extremePoints ℝ X, ∀ y ∈ extremePoints ℝ X, x ≠ y → ¬ IsEdge X x y →
        ({x, y} : Set E) = {a, p} ∨ ({x, y} : Set E) = {p, q} ∨ ({x, y} : Set E) = {q, b} := by
  rw [hsx] at hst hcl
  have hNq' : ∀ w, (q, w) ∈ nonEdges X (extremePoints ℝ X) → w = x ∨ w = y := fun w hw ↦ by
    by_contra h
    push Not at h
    exact hw.2.2.2 (hNq w hw.2.1 hw.2.2.1.symm h.1 h.2)
  refine ⟨t, x, q, y, hst.2.1, hx.2.1, hx.1, hy.2.1, hst.2.2.1.symm, htq, fun h ↦ hst.2.2.2 ?_,
    hx.2.2.1.symm, hxy, hy.2.2.1, fun h ↦ hst.2.2.2 h.symm, fun h ↦ hx.2.2.2 h.symm, hy.2.2.2,
    fun u hu w hw huw hn ↦ ?_⟩
  · rw [h]
    exact hexy
  have h : (u, w) ∈ nonEdges X (extremePoints ℝ X) := ⟨hu, hw, huw, hn⟩
  by_cases huq : u = q
  · rw [huq] at h ⊢
    rcases hNq' w h with rfl | rfl
    · exact Or.inr (Or.inl (pair_comm _ _))
    · exact Or.inr (Or.inr rfl)
  by_cases hwq : w = q
  · rw [hwq] at h ⊢
    rcases hNq' u (swap_mem_nonEdges h) with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (pair_comm _ _))
  rcases hcl u w h huq hwq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (pair_comm _ _)
  · exact Or.inl rfl

/-- **(b)**, the path: let `X` be a four-polytope with seven vertices
and eighteen edges whose facets are tetrahedra or triangular bipyramids (five vertices, nine edges).
Then there are distinct vertices `a, p, q, b` such that the nonedges of `X` are exactly `{a, p}`,
`{p, q}` and `{q, b}`. Some vertex `q` has two non-neighbours `x, y` (Step 1), and `x, y` are
adjacent (Step 3). The third nonedge avoids `q`, since `q` is adjacent to all other vertices, and is
not inside `N(q)`, which is pairwise adjacent (`isEdge_of_isEdge_of_degree_four`); so it is `{x, a}`
or `{y, a}` with `a ∈ N(q)` (Step 2), and the labelling follows (Step 4). -/
theorem exists_path_nonEdges_of_seven_eighteen (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h18 : Nat.card {K : Face X // K.rank = 2} = 18)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} =
      9)) :
    ∃ a p q b : E, a ∈ extremePoints ℝ X ∧ p ∈ extremePoints ℝ X ∧ q ∈ extremePoints ℝ X ∧
      b ∈ extremePoints ℝ X ∧ a ≠ p ∧ a ≠ q ∧ a ≠ b ∧ p ≠ q ∧ p ≠ b ∧ q ≠ b ∧
      ¬ IsEdge X a p ∧ ¬ IsEdge X p q ∧ ¬ IsEdge X q b ∧
      ∀ x ∈ extremePoints ℝ X, ∀ y ∈ extremePoints ℝ X, x ≠ y → ¬ IsEdge X x y →
        ({x, y} : Set E) = {a, p} ∨ ({x, y} : Set E) = {p, q} ∨ ({x, y} : Set E) = {q, b} := by
  obtain ⟨q, x, y, hx, hy, hxy⟩ := exists_nonEdges_ne_of_seven_eighteen hX h4 h7 h18 hTZ
  obtain ⟨hdeg, hNq⟩ := natCard_edges_mem_eq_four_of_nonEdges hX h4 h7 hx hy hxy
  have hexy : IsEdge X x y := isEdge_of_nonEdges_of_seven_eighteen hX h4 h7 h18 hTZ hx hy hxy
  set N := nonEdges X (extremePoints ℝ X) with hNdef
  -- the four ordered nonedges at `q`
  set S : Set (E × E) := {(q, x), (x, q), (q, y), (y, q)} with hS
  have hSN : S ⊆ N := by
    intro p hp
    simp only [hS, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hx
    · exact swap_mem_nonEdges hx
    · exact hy
    · exact swap_mem_nonEdges hy
  have hS4 : S.ncard = 4 := by
    have hqx := hx.2.2.1
    have hqy := hy.2.2.1
    rw [hS, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
    · simp [Prod.ext_iff, hqy]
    · simp [Prod.ext_iff, hqx.symm, hxy]
    · simp [Prod.ext_iff, hqx, hxy, hqy]
  have hM : (N \ S).ncard = 2 := by
    rw [ncard_sdiff hSN, ncard_nonEdges_eq_six hX h7 h18, hS4]
  obtain ⟨⟨s, t⟩, hst, hstS⟩ := nonempty_of_ncard_ne_zero (s := N \ S) (by omega)
  -- the third nonedge avoids `q`
  have hNq' : ∀ w, (q, w) ∈ N → w = x ∨ w = y := fun w hw ↦ by
    by_contra h
    push Not at h
    exact hw.2.2.2 (hNq w hw.2.1 hw.2.2.1.symm h.1 h.2)
  have hsq : s ≠ q := by
    rintro rfl
    rcases hNq' t hst with rfl | rfl <;> exact hstS (by simp [hS])
  have htq : t ≠ q := by
    rintro rfl
    rcases hNq' s (swap_mem_nonEdges hst) with rfl | rfl <;> exact hstS (by simp [hS])
  have hnotS : ∀ u w, u ≠ q → w ≠ q → (u, w) ∉ S := by
    intro u w hu hw h
    simp only [hS, mem_insert_iff, mem_singleton_iff, Prod.ext_iff] at h
    rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact hu h
    · exact hw h
    · exact hu h
    · exact hw h
  have hMeq : {(s, t), (t, s)} = N \ S := by
    refine eq_of_subset_of_ncard_le ?_ ?_ ((finite_nonEdges hX).subset sdiff_subset)
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨hst, hstS⟩
      · exact ⟨swap_mem_nonEdges hst, hnotS t s htq hsq⟩
    · rw [hM, ncard_pair fun h ↦ hst.2.2.1 (Prod.ext_iff.1 h).1]
  have hcl : ∀ u w, (u, w) ∈ N → u ≠ q → w ≠ q → (u = s ∧ w = t) ∨ (u = t ∧ w = s) := by
    intro u w h hu hw
    have hmem : (u, w) ∈ N \ S := ⟨h, hnotS u w hu hw⟩
    rw [← hMeq] at hmem
    simpa [Prod.ext_iff] using hmem
  -- Step 2: the third nonedge meets `{x, y}`
  have hmeet : s = x ∨ s = y ∨ t = x ∨ t = y := by
    by_contra h
    push Not at h
    obtain ⟨hsx, hsy, htx, hty⟩ := h
    exact hst.2.2.2 (isEdge_of_isEdge_of_degree_four hX h4 hTZ hx.1 hdeg
      (hNq s hst.1 hsq hsx hsy) (hNq t hst.2.1 htq htx hty) hst.2.2.1)
  -- Step 4: the labelling
  have hNq'' : ∀ w ∈ extremePoints ℝ X, w ≠ q → w ≠ y → w ≠ x → IsEdge X q w :=
    fun w hw hwq hwy hwx ↦ hNq w hw hwq hwx hwy
  have hcl' : ∀ u w, (u, w) ∈ N → u ≠ q → w ≠ q → (u = t ∧ w = s) ∨ (u = s ∧ w = t) :=
    fun u w h hu hw ↦ (hcl u w h hu hw).symm
  rcases hmeet with h | h | h | h
  · exact exists_path_of_third_nonEdge hx hy hxy hexy hNq hst htq h hcl
  · exact exists_path_of_third_nonEdge hy hx hxy.symm hexy.symm hNq'' hst htq h hcl
  · exact exists_path_of_third_nonEdge hx hy hxy hexy hNq (swap_mem_nonEdges hst) hsq h hcl'
  · exact exists_path_of_third_nonEdge hy hx hxy.symm hexy.symm hNq'' (swap_mem_nonEdges hst) hsq
      h hcl'

end KalaiD5.PolytopeSet
