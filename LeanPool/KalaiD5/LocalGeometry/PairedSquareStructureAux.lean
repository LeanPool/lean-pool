/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Geometry.ApexEdges
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Geometry.PolygonEdges

/-!
# Two square pyramids on a common square base: vertices and nonedges

Helpers for Steps 0-2 of the paired-square covers lemma. They are used by
`KalaiD5/LocalGeometry/PairedSquareStructure.lean`. These are general facts about a polytope `X`,
with no dimension-five argument. Write `V(F)` for `extremePoints ℝ (F : Set E)`.

* `nonEdges`, `PolytopeSet.ncard_nonEdges_add`, `nonEdges_face`: the ordered pairs of distinct
  vertices that are not edges number `f₀² - f₀ - 2 f₁` (`ncard_isEdge_pairs`), and for a face `F`
  the nonedges of `F` among its vertices are those of `X` (F1, `isEdge_face_iff`).
* `PolytopeSet.exists_extremePoints_eq_insert` (Step 0): if `C < Q` and `Q` has one vertex more,
  `V(Q) = V(C) ⊔ {a}` (`Face.extremePoints_ssubset_of_lt`).
* `PolytopeSet.isEdge_of_extremePoints_eq_insert` (Step 0): the apex `a` is
  then adjacent to every vertex of `C` (`isEdge_of_diff_eq_singleton`).
* Step 0: a ridge below two distinct facets lies in no third facet,
  `PolytopeSet.eq_or_eq_of_ridge_le`, now in `KalaiD5/Counting/FlagFibres.lean`,
  which this file imports.
* `PolytopeSet.exists_not_isEdge_of_ncard_eq_four` (Step 1): every vertex of a square has a
  non-neighbour in the square (F4, `natCard_polygon_edges_mem`).
* `PolytopeSet.ncard_extremePoints_inter_le_two_of_not_le` (Step 2 (2a)): a face not containing a
  `2`-face `C` shares at most two vertices with `C` (`Face.ncard_extremePoints_le_two`).
* `PolytopeSet.isEdge_of_mem_face_of_ncard_eq_three`: a face of rank at most `3` with three
  vertices is a triangle (`isEdge_of_ncard_extremePoints_eq`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Finite-set helpers -/

/-- A vertex of a face `G` of `X` is a vertex of `X` lying in `G`. -/
private theorem mem_extremePoints_face {G : Face X} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ X := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- A finite set `S` has `|S|² - |S|` ordered pairs of distinct elements. -/
private theorem ncard_offDiag_add {α : Type*} {S : Set α} (hS : S.Finite) :
    S.offDiag.ncard + S.ncard = S.ncard * S.ncard := by
  have h := Finset.offDiag_card hS.toFinset
  have h1 : S.offDiag = ↑hS.toFinset.offDiag := by
    rw [Finset.coe_offDiag, hS.coe_toFinset]
  rw [h1, Set.ncard_coe_finset, ← Set.ncard_coe_finset hS.toFinset, hS.coe_toFinset] at *
  have := Nat.le_mul_self S.ncard
  omega

/-! ### Nonedges -/

/-- The ordered pairs of distinct points of `S` that do not span an edge of `P`: for `S = V(P)`,
the ordered nonedges of `P`. -/
def nonEdges (P S : Set E) : Set (E × E) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ IsEdge P p.1 p.2}

/-- The nonedges of a face `F` of `X` among its vertices are the nonedges of `X` among them
(F1, `isEdge_face_iff`). -/
theorem nonEdges_face (F : Face X) :
    nonEdges (F : Set E) (extremePoints ℝ (F : Set E)) =
      nonEdges X (extremePoints ℝ (F : Set E)) := by
  ext p
  simp only [nonEdges, mem_ofPred_eq]
  refine ⟨fun ⟨h1, h2, h3, h⟩ ↦ ⟨h1, h2, h3, fun h' ↦ h ?_⟩,
    fun ⟨h1, h2, h3, h⟩ ↦ ⟨h1, h2, h3, fun h' ↦ h ?_⟩⟩
  · exact (isEdge_face_iff F (extremePoints_subset h1) (extremePoints_subset h2)).2 h'
  · exact (isEdge_face_iff F (extremePoints_subset h1) (extremePoints_subset h2)).1 h'

namespace PolytopeSet

/-- **The ordered nonedges of a polytope, counted**: `#nonedges + 2 f₁(P) + f₀(P) = f₀(P)²`. The
ordered pairs of distinct vertices split into nonedges and ordered edges (`ncard_isEdge_pairs`). -/
theorem ncard_nonEdges_add {P : Set E} (hP : PolytopeSet P) :
    (nonEdges P (extremePoints ℝ P)).ncard + 2 * Nat.card {G : Face P // G.rank = 2} +
      (extremePoints ℝ P).ncard = (extremePoints ℝ P).ncard * (extremePoints ℝ P).ncard := by
  have hV := hP.extremePoints_finite
  rw [← ncard_isEdge_pairs hP, ← ncard_offDiag_add hV]
  congr 1
  have hunion : (extremePoints ℝ P).offDiag =
      nonEdges P (extremePoints ℝ P) ∪ {p : E × E | IsEdge P p.1 p.2} := by
    ext p
    simp only [mem_offDiag, nonEdges, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : IsEdge P p.1 p.2
      · exact Or.inr h
      · exact Or.inl ⟨h1, h2, h3, h⟩
    · rintro (⟨h1, h2, h3, -⟩ | h)
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h.symm.mem_extremePoints_right, h.mem_extremePoints_right,
          (isEdge_iff_isFaceOf_segment.1 h).1⟩
  have hdisj : Disjoint (nonEdges P (extremePoints ℝ P)) {p : E × E | IsEdge P p.1 p.2} :=
    Set.disjoint_left.2 fun p hp hq ↦ hp.2.2.2 hq
  have hfin : (extremePoints ℝ P).offDiag.Finite := hV.offDiag
  rw [hunion, ncard_union_eq hdisj (hfin.subset (hunion ▸ subset_union_left))
    (hfin.subset (hunion ▸ subset_union_right))]

/-! ### Step 0: pyramids, apex edges and the diamond property -/

/-- **Step 0** of the paired square covers lemma: if `C < Q` are faces of a polytope `X` and `Q` has
exactly one vertex more than `C`, then `V(Q) = V(C) ⊔ {a}` for a vertex `a` of `X` outside `C`, as
`V(C) ⊊ V(Q)` (`Face.extremePoints_ssubset_of_lt`). -/
theorem exists_extremePoints_eq_insert (hX : PolytopeSet X) {C Q : Face X} (hCQ : C < Q)
    (hn : (extremePoints ℝ (Q : Set E)).ncard = (extremePoints ℝ (C : Set E)).ncard + 1) :
    ∃ a ∈ extremePoints ℝ X, a ∉ (C : Set E) ∧
      extremePoints ℝ (Q : Set E) = insert a (extremePoints ℝ (C : Set E)) := by
  have hss := Face.extremePoints_ssubset_of_lt hX hCQ
  obtain ⟨a, haQ, haC⟩ := exists_of_ssubset hss
  have hCfin := (C.isFaceOf.polytopeSet hX).extremePoints_finite
  have haX := (mem_extremePoints_face.1 haQ).2
  refine ⟨a, haX, fun h ↦ haC (mem_extremePoints_face.2 ⟨h, haX⟩), ?_⟩
  symm
  refine eq_of_subset_of_ncard_le (insert_subset haQ hss.subset) ?_
    (Q.isFaceOf.polytopeSet hX).extremePoints_finite
  rw [ncard_insert_of_notMem haC hCfin, hn]

/-- **Step 0** of the paired square covers lemma, the apex edges (`isEdge_of_diff_eq_singleton`): if
`V(Q) = V(C) ⊔ {a}` for faces `C ≤ Q` of `X` with `a ∉ C`, then `[a, s]` is an edge of `X` for
every vertex `s` of `C`. -/
theorem isEdge_of_extremePoints_eq_insert (hX : PolytopeSet X) {Q C : Face X} (hCQ : C ≤ Q)
    {a : E} (haC : a ∉ (C : Set E))
    (hQ : extremePoints ℝ (Q : Set E) = insert a (extremePoints ℝ (C : Set E))) {s : E}
    (hs : s ∈ extremePoints ℝ (C : Set E)) : IsEdge X a s := by
  let C' : Face (Q : Set E) := ⟨C, C.isFaceOf.of_subset Q.isFaceOf hCQ⟩
  have hdiff : extremePoints ℝ (Q : Set E) \ (C' : Set E) = {a} := by
    rw [hQ]
    ext z
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h | h, hzC⟩
      · exact h
      · exact absurd (extremePoints_subset h) hzC
    · rintro rfl
      exact ⟨Or.inl rfl, haC⟩
  have h := isEdge_of_diff_eq_singleton (Q.isFaceOf.polytopeSet hX) C' hdiff hs
  have haQ : a ∈ (Q : Set E) := extremePoints_subset (hQ ▸ mem_insert a _)
  exact (isEdge_face_iff Q haQ (hCQ (extremePoints_subset hs))).1 h

/-! ### Squares and triangles -/

/-- **Step 1** of the paired square covers lemma, the diagonals: every vertex `s` of a square `C`
(rank `3`, four vertices) has a vertex `s' ≠ s` of `C` with `[s, s']` not an edge of `X`, since
`s` has only two neighbours in the polygon `C` (`natCard_polygon_edges_mem`, F4) and these are its
neighbours in `X` inside `C`. -/
theorem exists_not_isEdge_of_ncard_eq_four (hX : PolytopeSet X) {C : Face X} (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) {s : E}
    (hs : s ∈ extremePoints ℝ (C : Set E)) :
    ∃ s' ∈ extremePoints ℝ (C : Set E), s' ≠ s ∧ ¬ IsEdge X s s' := by
  have hCp : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have h2 := hCp.natCard_polygon_edges_mem (Face.finrank_vectorSpan_of_rank_eq_add_one C hC) hs
  rw [hCp.natCard_edges_mem_eq_ncard_isEdge hs] at h2
  obtain ⟨s', hs', hs'N⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (s := {w | IsEdge (C : Set E) s w}) (t := extremePoints ℝ (C : Set E) \ {s})
    (by rw [h2, ncard_sdiff_singleton_of_mem hs, hC4]; norm_num)
    (hCp.extremePoints_finite.subset fun _ h ↦ h.mem_extremePoints_right)
  refine ⟨s', hs'.1, hs'.2, fun h ↦ hs'N ?_⟩
  exact (isEdge_face_iff C (extremePoints_subset hs) (extremePoints_subset hs'.1)).2 h

/-- **Step 2** (2a) of the paired square covers lemma: a face `R` of `X` not containing the face
`C` of rank `3` shares at most two vertices with `C`: `R ∩ C` is a face of `X` below `C` and not
`C`, so
of rank at most `2` (`Face.ncard_extremePoints_le_two`), and its vertices are `V(R) ∩ V(C)`
(`IsFaceOf.extremePoints_inter`). -/
theorem ncard_extremePoints_inter_le_two_of_not_le (hX : PolytopeSet X) {C R : Face X}
    (hC : C.rank = 3) (hCR : ¬ C ≤ R) :
    (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E)).ncard ≤ 2 := by
  let K : Face X := ⟨(R : Set E) ∩ C, R.isFaceOf.inter C.isFaceOf⟩
  have hKC : K < C := lt_of_le_of_ne (fun _ h ↦ h.2) fun h ↦ hCR fun z hz ↦ by
    have : z ∈ (K : Set E) := by rw [h]; exact hz
    exact this.1
  have := Face.rank_strictMono hX hKC
  have hV : extremePoints ℝ (K : Set E) =
      extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E) :=
    R.isFaceOf.extremePoints_inter C.isFaceOf
  rw [← hV]
  exact Face.ncard_extremePoints_le_two hX K (by omega)

/-- Two distinct vertices of a face `K` of rank at most `3` with
three vertices span an edge of `X`. The face has rank `3` (a face of rank at most `2` has at most
two vertices), so it is a triangle (`isEdge_of_ncard_extremePoints_eq`) and its edges are
edges of `X` (`isEdge_face_iff`). -/
theorem isEdge_of_mem_face_of_ncard_eq_three (hX : PolytopeSet X) {K : Face X} (hK : K.rank ≤ 3)
    (h3 : (extremePoints ℝ (K : Set E)).ncard = 3) {p q : E}
    (hp : p ∈ extremePoints ℝ (K : Set E)) (hq : q ∈ extremePoints ℝ (K : Set E)) (hpq : p ≠ q) :
    IsEdge X p q := by
  have hK3 : K.rank = 3 := by
    by_contra h
    have := Face.ncard_extremePoints_le_two hX K (by omega)
    omega
  have h2 := Face.finrank_vectorSpan_of_rank_eq_add_one K (k := 2) hK3
  have hKp : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  exact (isEdge_face_iff K (extremePoints_subset hp) (extremePoints_subset hq)).1
    (hKp.isEdge_of_ncard_extremePoints_eq (by rw [h3, h2]) hp hq hpq)

end PolytopeSet

end KalaiD5
