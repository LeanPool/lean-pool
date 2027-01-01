/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Data.Set.Card.Arithmetic
public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.Rigidity.Induced
public import LeanPool.KalaiD5.Rigidity.PolygonIsostatic

/-!
# The bar count of the triangulated two-skeleton

* `PolytopeSet.ncard_twoSkeleton`: `|B_P| = f_1(P) + ∑_C (f_0(C) - 3)`, the sum over the `2`-faces
  `C`, in `ℤ`. No dimension hypothesis is needed: without `2`-faces `B_P` is the set of edges and
  the sum is empty.
* `edgeBars` and `fanDiagonals`: the two kinds of bars (`twoSkeleton_eq_union`).
* `PolytopeSet.ncard_edgeBars`: the vertex pairs of edges are `f_1` distinct bars.
* `PolytopeSet.ncard_polygonNbrs`: a vertex of a `2`-face lies in exactly two edges of it
  (`PolytopeSet.natCard_polygon_edges_mem`).
* `PolytopeSet.ncard_fanDiagonals_add_three`: `|D_C| + 3 = f_0(C)`.
* `PolytopeSet.eq_of_mem_fanDiagonals` and `fanDiagonals_disjoint_edgeBars`: the union is disjoint
  (`Face.eq_of_not_isEdge` and the `¬ IsEdge` clause).
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- The vertex pairs `s(x, y)` of the edges `[x, y]` of `P`, as bars. -/
def edgeBars (P : Set E) : Set (Sym2 E) :=
  {e | ∃ x y, e = s(x, y) ∧ IsEdge P x y}

/-- The fan diagonals `D_C` of a face `C` of `P`: the pairs
`s(apex C, y)`, `y` a vertex of `C` other than the apex with `[apex C, y]` not an edge of `P`. -/
def fanDiagonals (P : Set E) (a : ApexChoice P) (C : Face P) : Set (Sym2 E) :=
  {e | ∃ y, e = s(a.apex C, y) ∧ y ∈ Set.extremePoints ℝ (C : Set E) ∧ y ≠ a.apex C ∧
    ¬ IsEdge P (a.apex C) y}

/-- The vertices of the face `C` that are joined to `c` by an edge of `P`. -/
def polygonNbrs (P : Set E) (C : Face P) (c : E) : Set E :=
  {y | y ∈ Set.extremePoints ℝ (C : Set E) ∧ y ≠ c ∧ IsEdge P c y}

/-- `B_P` is the edges together with the fan diagonals of the `2`-faces (`rank = 3`). -/
theorem twoSkeleton_eq_union (P : Set E) (a : ApexChoice P) :
    twoSkeleton P a = edgeBars P ∪ ⋃ C : {C : Face P // C.rank = 3}, fanDiagonals P a C := by
  ext e
  constructor
  · rintro ⟨x, y, rfl, h | ⟨C, hC, rfl, hy, hyx, hn⟩⟩
    · exact Or.inl ⟨x, y, rfl, h⟩
    · exact Or.inr (mem_iUnion.2 ⟨⟨C, hC⟩, y, rfl, hy, hyx, hn⟩)
  · rintro (⟨x, y, rfl, h⟩ | h)
    · exact ⟨x, y, rfl, Or.inl h⟩
    · obtain ⟨⟨C, hC⟩, y, rfl, hy, hyx, hn⟩ := mem_iUnion.1 h
      exact ⟨_, y, rfl, Or.inr ⟨C, hC, rfl, hy, hyx, hn⟩⟩

/-- Two segments with the same underlying set have the same pair of endpoints. -/
theorem sym2_eq_of_segment_eq {x y x' y' : E} (h : segment ℝ x y = segment ℝ x' y') :
    s(x, y) = s(x', y') := by
  have := congrArg (Set.extremePoints ℝ) h
  rw [extremePoints_segment, extremePoints_segment] at this
  rcases Set.pair_eq_pair_iff.1 this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

/-! ### The edges -/

/-- The vertex pairs of edges are `f_1(P)` distinct bars: the edges of `P` are
the segments `[x, y]` that are faces of rank `2`, and a segment determines its endpoints. -/
theorem PolytopeSet.ncard_edgeBars (hP : PolytopeSet P) :
    (edgeBars P).ncard = Nat.card {G : Face P // G.rank = 2} := by
  let L : Sym2 E → Set E := Sym2.lift ⟨fun x y ↦ segment ℝ x y, segment_symm ℝ⟩
  have hL : ∀ x y, L s(x, y) = segment ℝ x y := fun _ _ ↦ rfl
  have h1 : Nat.card {G : Face P // G.rank = 2} =
      ((↑) '' {G : Face P | G.rank = 2} : Set (Set E)).ncard := by
    rw [Set.ncard_image_of_injective _ SetLike.coe_injective, ← Nat.card_coe_set_eq]
    rfl
  have h2 : ((↑) '' {G : Face P | G.rank = 2} : Set (Set E)) = L '' edgeBars P := by
    ext S
    constructor
    · rintro ⟨G, hG, rfl⟩
      obtain ⟨v, -, w, -, -, hvw⟩ := (Face.rank_eq_two_iff hP G).1 hG
      exact ⟨s(v, w), ⟨v, w, rfl, G, hG, hvw⟩, by rw [hL]; exact hvw.symm⟩
    · rintro ⟨_, ⟨x, y, rfl, G, hG, hxy⟩, rfl⟩
      exact ⟨G, hG, by rw [hL]; exact hxy⟩
  have hinj : Set.InjOn L (edgeBars P) := by
    rintro _ ⟨x, y, rfl, -⟩ _ ⟨x', y', rfl, -⟩ h
    exact sym2_eq_of_segment_eq (by simpa only [hL] using h)
  rw [h1, h2, hinj.ncard_image]

/-! ### The neighbours of a vertex in a polygon -/

/-- **A vertex of a `2`-face lies in exactly two edges of it**: exactly two vertices of `C` are
joined to `c` by an edge of `P`. -/
theorem PolytopeSet.ncard_polygonNbrs (hP : PolytopeSet P) {C : Face P} (hC : C.rank = 3) {c : E}
    (hc : c ∈ Set.extremePoints ℝ (C : Set E)) : (polygonNbrs P C c).ncard = 2 := by
  have hCne : (C : Set E).Nonempty := ⟨c, hc.1⟩
  have hpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hP
  have h2 : Module.finrank ℝ (vectorSpan ℝ (C : Set E)) = 2 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one C hCne
    omega
  have hcard := hpoly.natCard_polygon_edges_mem h2 hc
  have hseg : ∀ y ∈ polygonNbrs P C c, IsFaceOf (segment ℝ c y) (C : Set E) := fun y hy ↦
    (isEdge_iff_isFaceOf_segment.1 hy.2.2).2.of_subset C.isFaceOf
      (C.isFaceOf.convex.segment_subset hc.1 hy.1.1)
  let f : polygonNbrs P C c → {G : Face (C : Set E) // G.rank = 2 ∧ c ∈ (G : Set E)} := fun y ↦
    ⟨⟨segment ℝ c y.val, hseg y.val y.property⟩,
      (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 y.property.2.1.symm, left_mem_segment ℝ _ _⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro y y' h
      have h' : segment ℝ c y.val = segment ℝ c y'.val := congrArg (fun G ↦ (G.val : Set E)) h
      exact Subtype.ext (Sym2.congr_right.1 (sym2_eq_of_segment_eq h'))
    · rintro ⟨G, hG2, hcG⟩
      obtain ⟨v, hv, w, hw, hvw, hGseg⟩ := (Face.rank_eq_two_iff hpoly G).1 hG2
      have hcext : c ∈ Set.extremePoints ℝ (G : Set E) :=
        inter_extremePoints_subset_extremePoints_of_subset
          (show (G : Set E) ⊆ (C : Set E) from G.isFaceOf.isExtreme.subset) ⟨hcG, hc⟩
      rw [hGseg, extremePoints_segment] at hcext
      have key : ∀ y ∈ Set.extremePoints ℝ (C : Set E), c ≠ y → (G : Set E) = segment ℝ c y →
          ∃ z, f z = ⟨G, hG2, hcG⟩ := fun y hy hcy hGy ↦ by
        have hGP : IsFaceOf (G : Set E) P := G.isFaceOf.trans C.isFaceOf
        have hP' : IsEdge P c y := isEdge_iff_isFaceOf_segment.2 ⟨hcy, hGy ▸ hGP⟩
        exact ⟨⟨y, hy, hcy.symm, hP'⟩, Subtype.ext (SetLike.coe_injective hGy.symm)⟩
      rcases hcext with rfl | rfl
      · exact key w hw hvw hGseg
      · exact key v hv hvw.symm (hGseg.trans (segment_symm ℝ _ _))
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hbij), hcard]

/-! ### The fan diagonals of a `2`-face -/

/-- **The number of fan diagonals**: `|D_C| = f_0(C) - 3`, as
`|D_C| + 3 = f_0(C)`: the apex is one vertex, and exactly two others span an edge with it
(`PolytopeSet.ncard_polygonNbrs`). -/
theorem PolytopeSet.ncard_fanDiagonals_add_three (hP : PolytopeSet P) (a : ApexChoice P)
    {C : Face P} (hC : C.rank = 3) :
    (fanDiagonals P a C).ncard + 3 = (Set.extremePoints ℝ (C : Set E)).ncard := by
  have hc := a.apex_mem C hC
  have hfin := (C.isFaceOf.polytopeSet hP).extremePoints_finite
  set c := a.apex C
  let Y : Set E := {y | y ∈ Set.extremePoints ℝ (C : Set E) ∧ y ≠ c ∧ ¬ IsEdge P c y}
  have hD : fanDiagonals P a C = (fun y ↦ s(c, y)) '' Y := by
    ext e
    constructor
    · rintro ⟨y, rfl, h⟩
      exact ⟨y, h, rfl⟩
    · rintro ⟨y, h, rfl⟩
      exact ⟨y, rfl, h⟩
  have hDc : (fanDiagonals P a C).ncard = Y.ncard := by
    rw [hD, Set.ncard_image_of_injective _ fun y y' h ↦ Sym2.congr_right.1 h]
  have hsplit : Set.extremePoints ℝ (C : Set E) = insert c (Y ∪ polygonNbrs P C c) := by
    ext y
    constructor
    · intro hy
      by_cases hyc : y = c
      · exact Or.inl hyc
      · by_cases he : IsEdge P c y
        · exact Or.inr (Or.inr ⟨hy, hyc, he⟩)
        · exact Or.inr (Or.inl ⟨hy, hyc, he⟩)
    · rintro (rfl | ⟨hy, -⟩ | ⟨hy, -⟩) <;> assumption
  have hdisj : Disjoint Y (polygonNbrs P C c) :=
    Set.disjoint_left.2 fun y hy hy' ↦ hy.2.2 hy'.2.2
  have hcn : c ∉ Y ∪ polygonNbrs P C c := by
    rintro (h | h)
    · exact h.2.1 rfl
    · exact h.2.1 rfl
  have hYf : Y.Finite := hfin.subset fun y hy ↦ hy.1
  have hNf : (polygonNbrs P C c).Finite := hfin.subset fun y hy ↦ hy.1
  rw [hsplit, Set.ncard_insert_of_notMem hcn (hYf.union hNf), Set.ncard_union_eq hdisj hYf hNf,
    hP.ncard_polygonNbrs hC hc, hDc]

/-- A fan diagonal determines its `2`-face, so the fan diagonals of distinct `2`-faces are disjoint
(the diagonal-smallest-face lemma, via `Face.eq_of_not_isEdge`). -/
theorem PolytopeSet.eq_of_mem_fanDiagonals (hP : PolytopeSet P) (a : ApexChoice P)
    {C C' : Face P} (hC : C.rank = 3) (hC' : C'.rank = 3) {e : Sym2 E}
    (he : e ∈ fanDiagonals P a C) (he' : e ∈ fanDiagonals P a C') : C = C' := by
  obtain ⟨y, rfl, hy, hyc, hn⟩ := he
  obtain ⟨y', hy'e, hy', hyc', hn'⟩ := he'
  have hxC := a.apex_mem C hC
  have hxC' := a.apex_mem C' hC'
  rcases Sym2.eq_iff.1 hy'e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1] at hxC'
    rw [← h2] at hy'
    exact Face.eq_of_not_isEdge hP hC hC' hxC hy hxC' hy' hyc.symm hn
  · rw [← h2] at hxC'
    rw [← h1] at hy'
    exact Face.eq_of_not_isEdge hP hC hC' hxC hy hy' hxC' hyc.symm hn

/-- The vertex pairs of edges are not fan diagonals. -/
theorem fanDiagonals_disjoint_edgeBars (a : ApexChoice P) (C : Face P) :
    Disjoint (fanDiagonals P a C) (edgeBars P) := by
  refine Set.disjoint_left.2 ?_
  rintro e ⟨y, rfl, -, -, hn⟩ ⟨x, z, hxz, h⟩
  rcases Sym2.eq_iff.1 hxz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hn (h1 ▸ h2 ▸ h)
  · exact hn (h1 ▸ h2 ▸ h.symm)

/-! ### The bar count -/

/-- **The bar count**: for every polytope `P` and every apex choice,
`|B_P| = f_1(P) + ∑_C (f_0(C) - 3)` in `ℤ`, the sum running over the `2`-faces `C` (faces of
rank `3`). The Lean statement drops the hypothesis `dim P ≥ 2` (it is not needed): without
`2`-faces `B_P` is the set of edges and the sum is empty. -/
theorem PolytopeSet.ncard_twoSkeleton (hP : PolytopeSet P) (a : ApexChoice P) :
    ((twoSkeleton P a).ncard : ℤ) = Nat.card {G : Face P // G.rank = 2} +
      ∑ᶠ C : {C : Face P // C.rank = 3}, (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) := by
  have hfin := hP.finite_face
  have : Finite {C : Face P // C.rank = 3} := Subtype.finite
  have := Fintype.ofFinite {C : Face P // C.rank = 3}
  have hsk := twoSkeleton_eq_union P a
  have hDfin : ∀ C : {C : Face P // C.rank = 3}, (fanDiagonals P a C).Finite := fun C ↦
    (hP.finite_twoSkeleton a).subset (by
      rw [hsk]
      exact Set.subset_union_of_subset_right
        (Set.subset_iUnion (fun C : {C : Face P // C.rank = 3} ↦ fanDiagonals P a C) C) _)
  have hEfin : (edgeBars P).Finite :=
    (hP.finite_twoSkeleton a).subset (by rw [hsk]; exact subset_union_left)
  have hpair : Pairwise (Function.onFun Disjoint fun C : {C : Face P // C.rank = 3} ↦
      fanDiagonals P a C) := fun C C' hne ↦
    Set.disjoint_left.2 fun e he he' ↦
      hne (Subtype.ext (hP.eq_of_mem_fanDiagonals a C.property C'.property he he'))
  have hdisj : Disjoint (edgeBars P) (⋃ C : {C : Face P // C.rank = 3}, fanDiagonals P a C) :=
    Set.disjoint_left.2 fun e he he' ↦ by
      obtain ⟨C, hC⟩ := mem_iUnion.1 he'
      exact Set.disjoint_left.1 (fanDiagonals_disjoint_edgeBars a C) hC he
  have hcard : (twoSkeleton P a).ncard =
      Nat.card {G : Face P // G.rank = 2} +
        ∑ᶠ C : {C : Face P // C.rank = 3}, (fanDiagonals P a C).ncard := by
    rw [hsk, Set.ncard_union_eq hdisj hEfin (Set.finite_iUnion hDfin),
      Set.ncard_iUnion_of_finite hDfin hpair, hP.ncard_edgeBars]
  rw [hcard, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have := hP.ncard_fanDiagonals_add_three a C.property
  omega

end KalaiD5
