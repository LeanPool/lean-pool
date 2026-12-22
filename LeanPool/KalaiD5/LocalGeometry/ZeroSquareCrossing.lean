/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.LocalGeometry.DegreeFourVertex
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.LocalGeometry.OmittedPairs
public import LeanPool.KalaiD5.LocalGeometry.ZeroSquarePairs

/-!
# The crossing and the cross edges at the zero square-cost floor

This is Steps 3-5 of the zero-square structure theorem, read on `F` itself (the source argument
works on the polar `H = F°`).

Let `X` be a polytope of dimension `4` with `f₀ = 8`, `f₁ = 20`, `f₃ = 8` whose facets have at most
five vertices, and `x, x', y, y'` the vertices of `exists_noncofacial_pairs_of_zeroSquare`.
`Φ(t)` is the set of facets through `t`.

* Step 3 (degrees): `|Φ(t)| = 4`, so `β_t = 0`, and `α_t ≤ 2 β_t`
(`two_mul_facetExcess_sub_degreeExcess`
  with `edgeDefect_nonneg`) together with `deg t ≥ 4` (`finrank_le_natCard_edges_mem`)
  gives `deg t = 4`. Two vertices with at most two common facets are not adjacent, as an edge lies
  in at least three facets (`three_le_natCard_facets_supset_edge`).
* Step 4 (the crossing): `k = |Φ(x) ∩ Φ(y)|` satisfies `|Φ(x) ∩ Φ(y')| = |Φ(x') ∩ Φ(y)| = 4 - k`
  and `|Φ(x') ∩ Φ(y')| = k`. For `k = 0, 4` two vertices lie in the same facets, against
  `exists_facet_mem_notMem`. For `k = 2` the four vertices are pairwise nonadjacent while
  every facet contains two of them, so no facet is a tetrahedron
  (`isEdge_of_ncard_extremePoints_eq`), against the two tetrahedral facets of
  `natCard_facetKinds_of_sparse`. So
  `k ∈ {1, 3}`, and for `k = 1` the names `y, y'` are exchanged.
* Step 5 (the cross edges): if `x ≁ y` with `k = 3`, then the neighbours of `x`, which are four
  vertices avoiding `x, x', y, y'`, fill the remaining four vertices `Y`; each of the three facets
  through `x, y` contains three of them (`natCard_facets_mem_eq_four_of_degree_four`), so the
  three facets have a third common vertex, against `ncard_extremePoints_inter_inter_le_two`.

All counts are `Set.ncard`s or `Nat.card`s, compared in `ℕ` without subtraction.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]


/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

namespace PolytopeSet

variable {X : Set E}

/-! ### Facets through a vertex -/

/-- `Φ(t)`: the facets (faces of rank `4`) of `X` through `t`. -/
private def facetsAt (X : Set E) (t : E) : Set (Face X) :=
  {G | G.rank = 4 ∧ t ∈ (G : Set E)}

omit [FiniteDimensional ℝ E] in
private theorem natCard_facetsAt (X : Set E) (t : E) :
    Nat.card {G : Face X // G.rank = 4 ∧ t ∈ (G : Set E)} = (facetsAt X t).ncard := by
  exact Nat.card_coe_set_eq (facetsAt X t)

omit [FiniteDimensional ℝ E] in
private theorem finite_facetsAt (hX : PolytopeSet X) (s : Set (Face X)) : s.Finite := by
  have := hX.finite_face
  exact Set.toFinite _

omit [AddCommGroup E] [Module ℝ E] in
/-- Three three-element subsets of a four-element set have a common element. -/
private theorem exists_mem_inter_of_ncard {Y T₁ T₂ T₃ : Set E} (hYf : Y.Finite) (hY : Y.ncard = 4)
    (h₁ : T₁ ⊆ Y) (h₂ : T₂ ⊆ Y) (h₃ : T₃ ⊆ Y) (c₁ : T₁.ncard = 3) (c₂ : T₂.ncard = 3)
    (c₃ : T₃.ncard = 3) : ∃ z ∈ Y, z ∈ T₁ ∧ z ∈ T₂ ∧ z ∈ T₃ := by
  have hd : ∀ {T : Set E}, T ⊆ Y → T.ncard = 3 → (Y \ T).ncard = 1 := fun hT hc ↦ by
    rw [Set.ncard_sdiff hT (hYf.subset hT), hY, hc]
  have hfin : ∀ T : Set E, (Y \ T).Finite := fun T ↦ hYf.sdiff
  have hlt : ((Y \ T₁) ∪ (Y \ T₂) ∪ (Y \ T₃)).ncard < Y.ncard := by
    have a := Set.ncard_union_le ((Y \ T₁) ∪ (Y \ T₂)) (Y \ T₃)
    have b := Set.ncard_union_le (Y \ T₁) (Y \ T₂)
    rw [hd h₁ c₁, hd h₂ c₂, hd h₃ c₃] at *
    omega
  obtain ⟨z, hzY, hz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    (((hfin T₁).union (hfin T₂)).union (hfin T₃))
  simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at hz
  exact ⟨z, hzY, hz.1.1 hzY, hz.1.2 hzY, hz.2 hzY⟩

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)

include hX h4 in
omit [FiniteDimensional ℝ E] in
/-- Two vertices with at most two common facets are nonadjacent: an edge lies in at least three
facets (`three_le_natCard_facets_supset_edge`). -/
private theorem not_isEdge_of_ncard_inter_le {a b : E}
    (h : (facetsAt X a ∩ facetsAt X b).ncard ≤ 2) : ¬ IsEdge X a b := fun hab ↦ by
  have h3 := hX.three_le_natCard_facets_supset_edge h4 hab
  have h3' : 3 ≤ {G : Face X | G.rank = 4 ∧ segment ℝ a b ⊆ (G : Set E)}.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact h3
  have hsub : {G : Face X | G.rank = 4 ∧ segment ℝ a b ⊆ (G : Set E)} ⊆
      facetsAt X a ∩ facetsAt X b := fun G ⟨hG, hs⟩ ↦
    ⟨⟨hG, hs (left_mem_segment ℝ a b)⟩, ⟨hG, hs (right_mem_segment ℝ a b)⟩⟩
  have := Set.ncard_le_ncard hsub (finite_facetsAt hX _)
  omega

include hX in
omit h4 in
omit [FiniteDimensional ℝ E] in
/-- Two vertices of a tetrahedral facet span an edge of `X` (`isEdge_of_ncard_extremePoints_eq`, and
`isEdge_face_iff`). -/
private theorem isEdge_of_tetrahedral_facet {G : Face X} (hG : G.rank = 4)
    (hn : (V (G : Set E)).ncard = 4) {p q : E} (hp : p ∈ V X) (hq : q ∈ V X)
    (hpG : p ∈ (G : Set E)) (hqG : q ∈ (G : Set E)) (hpq : p ≠ q) : IsEdge X p q := by
  have hGne : (G : Set E).Nonempty := ⟨p, hpG⟩
  have h3 := Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hp' : p ∈ V (G : Set E) := G.isFaceOf.extremePoints_eq.ge ⟨hpG, hp⟩
  have hq' : q ∈ V (G : Set E) := G.isFaceOf.extremePoints_eq.ge ⟨hqG, hq⟩
  exact (isEdge_face_iff G hpG hqG).1
    (hGp.isEdge_of_ncard_extremePoints_eq (by rw [hn, h3]) hp' hq' hpq)

/-! ### Step 3: degrees -/

include hX h4 in
omit [FiniteDimensional ℝ E] in
/-- **Step 3.** If every facet contains exactly one of `a, b`, then
`a` lies in exactly four facets and has degree `4`: `β_a = 0`, `α_a ≤ 2 β_a`
(`degreeExcess_le_two_mul_facetExcess`) and `deg a ≥ 4` (`finrank_le_natCard_edges_mem`). -/
private theorem degree_eq_four (hf8 : Nat.card {K : Face X // K.rank = 4} = 8) {a b : E}
    (ha : a ∈ V X) (hb : b ∈ V X)
    (hab : ∀ G : Face X, G.rank = 4 → (a ∈ (G : Set E) ↔ b ∉ (G : Set E))) :
    (facetsAt X a).ncard = 4 ∧
      Nat.card {K : Face X // K.rank = 2 ∧ a ∈ (K : Set E)} = 4 := by
  have hge : ∀ v ∈ V X, 4 ≤ (facetsAt X v).ncard := fun v hv ↦ by
    have := hX.finrank_le_natCard_facets_mem hv
    rw [h4] at this
    rwa [natCard_facetsAt] at this
  have hcov : {G : Face X | G.rank = 4} = facetsAt X a ∪ facetsAt X b := by
    ext G
    simp only [mem_ofPred_eq, facetsAt, mem_union]
    refine ⟨fun hG ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
    by_cases h : a ∈ (G : Set E)
    · exact Or.inl ⟨hG, h⟩
    · exact Or.inr ⟨hG, by_contra fun hb' ↦ h ((hab G hG).2 hb')⟩
  have hdisj : Disjoint (facetsAt X a) (facetsAt X b) := Set.disjoint_left.2 fun G hGa hGb ↦
    (hab G hGa.1).1 hGa.2 hGb.2
  have h8 : (facetsAt X a).ncard + (facetsAt X b).ncard = 8 := by
    rw [← Set.ncard_union_eq hdisj (finite_facetsAt hX _) (finite_facetsAt hX _), ← hcov,
      ← Nat.card_coe_set_eq]
    exact hf8
  have hA := hge a ha
  have hB := hge b hb
  have hfa : (facetsAt X a).ncard = 4 := by omega
  refine ⟨hfa, le_antisymm ?_ ?_⟩
  · have := hX.degreeExcess_le_two_mul_facetExcess h4 ha
    simp only [degreeExcess, facetExcess, natCard_facetsAt, hfa] at this
    omega
  · have := hX.finrank_le_natCard_edges_mem ha
    rwa [h4] at this

/-! ### Step 4: the crossing -/

include hX in
omit h4 in
omit [FiniteDimensional ℝ E] in
/-- Each vertex `a ∈ X` lies in as many facets with `b` as without `b'`: if every facet contains
exactly one of `b, b'`, the facets through `a` split into those through `b` and those through
`b'`. -/
private theorem ncard_inter_add_ncard_inter {b b' : E}
    (hbb : ∀ G : Face X, G.rank = 4 → (b ∈ (G : Set E) ↔ b' ∉ (G : Set E))) (a : E) :
    (facetsAt X a ∩ facetsAt X b).ncard + (facetsAt X a ∩ facetsAt X b').ncard =
      (facetsAt X a).ncard := by
  have hdiff : facetsAt X a \ facetsAt X b = facetsAt X a ∩ facetsAt X b' := by
    ext G
    simp only [mem_sdiff, mem_inter_iff, facetsAt, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hG, ha⟩, hb⟩
      exact ⟨⟨hG, ha⟩, hG, by_contra fun h ↦ hb ⟨hG, (hbb G hG).2 h⟩⟩
    · rintro ⟨⟨hG, ha⟩, -, hb'⟩
      exact ⟨⟨hG, ha⟩, fun h ↦ (hbb G hG).1 h.2 hb'⟩
  rw [← hdiff]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (finite_facetsAt hX _)

include hX in
omit h4 in
omit [FiniteDimensional ℝ E] in
/-- Vertices `a, a'` with no facet containing both and exactly one in every facet have no common
facet. -/
private theorem ncard_inter_partner {a a' : E}
    (haa : ∀ G : Face X, G.rank = 4 → (a ∈ (G : Set E) ↔ a' ∉ (G : Set E))) :
    (facetsAt X a ∩ facetsAt X a').ncard = 0 := by
  rw [Set.ncard_eq_zero (finite_facetsAt hX _), Set.eq_empty_iff_forall_notMem]
  rintro G ⟨⟨hG, ha⟩, -, ha'⟩
  exact (haa G hG).1 ha ha'

include hX h4 in
omit [FiniteDimensional ℝ E] in
/-- Two vertices `x, y'` with no common facet, with `y` in exactly the facets without `y'`, are
equal: `x` and `y` would be separated by a facet (`exists_facet_mem_notMem`). -/
private theorem eq_of_inter_eq_empty {x y y' : E} (hx : x ∈ V X) (hy : y ∈ V X)
    (hyy : ∀ G : Face X, G.rank = 4 → (y ∈ (G : Set E) ↔ y' ∉ (G : Set E)))
    (hemp : facetsAt X x ∩ facetsAt X y' = ∅) : x = y := by
  by_contra hne
  obtain ⟨F, hF, hxF, hyF⟩ := exists_facet_mem_notMem hX hx (extremePoints_subset hy)
    (Ne.symm hne)
  rw [h4] at hF
  have hy'F : y' ∈ (F : Set E) := by_contra fun h ↦ hyF ((hyy F hF).2 h)
  exact (Set.eq_empty_iff_forall_notMem.1 hemp) F ⟨⟨hF, hxF⟩, hF, hy'F⟩

include hX h4 in
omit [FiniteDimensional ℝ E] in
/-- **Step 4, `k = 2`.** If the four vertices `x, x', y, y'` split the
facets as in `exists_noncofacial_pairs_of_zeroSquare`, each of `x, y`, `x, y'`, `x', y`, `x', y'`
lies in at most two common facets
(hence is a nonedge), then the two tetrahedral facets of `natCard_facetKinds_of_sparse` give an edge
`[p, q]` among them: a contradiction. -/
private theorem false_of_pairwise_nonadjacent (hn8 : (V X).ncard = 8)
    (h20 : Nat.card {K : Face X // K.rank = 2} = 20)
    (hf8 : Nat.card {K : Face X // K.rank = 4} = 8)
    (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5) {x x' y y' : E}
    (hx : x ∈ V X) (hx' : x' ∈ V X) (hy : y ∈ V X) (hy' : y' ∈ V X)
    (hpx : ∀ G : Face X, G.rank = 4 → (x ∈ (G : Set E) ↔ x' ∉ (G : Set E)))
    (hpy : ∀ G : Face X, G.rank = 4 → (y ∈ (G : Set E) ↔ y' ∉ (G : Set E)))
    (hxy : x ≠ y) (hxy' : x ≠ y') (hx'y : x' ≠ y) (hx'y' : x' ≠ y')
    (n₁ : ¬ IsEdge X x y) (n₂ : ¬ IsEdge X x y') (n₃ : ¬ IsEdge X x' y)
    (n₄ : ¬ IsEdge X x' y') : False := by
  obtain ⟨-, hZ, hT⟩ := natCard_facetKinds_of_sparse hX h4 hn8 h20.le hcap
  have he : facetSurplus X = 3 := by
    unfold facetSurplus
    rw [hf8]
    norm_num
  rw [he] at hT
  have hpos : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} ≠ 0 := by
    omega
  obtain ⟨⟨G, hG, hn⟩⟩ := (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero hpos)).1
  by_cases hxG : x ∈ (G : Set E) <;> by_cases hyG : y ∈ (G : Set E)
  · exact n₁ (isEdge_of_tetrahedral_facet hX hG hn hx hy hxG hyG hxy)
  · have hy'G : y' ∈ (G : Set E) := by_contra fun h ↦ hyG ((hpy G hG).2 h)
    exact n₂ (isEdge_of_tetrahedral_facet hX hG hn hx hy' hxG hy'G hxy')
  · have hx'G : x' ∈ (G : Set E) := by_contra fun h ↦ hxG ((hpx G hG).2 h)
    exact n₃ (isEdge_of_tetrahedral_facet hX hG hn hx' hy hx'G hyG hx'y)
  · have hx'G : x' ∈ (G : Set E) := by_contra fun h ↦ hxG ((hpx G hG).2 h)
    have hy'G : y' ∈ (G : Set E) := by_contra fun h ↦ hyG ((hpy G hG).2 h)
    exact n₄ (isEdge_of_tetrahedral_facet hX hG hn hx' hy' hx'G hy'G hx'y')

/-! ### Step 5: the cross edges -/

include hX h4 in
omit [FiniteDimensional ℝ E] in
/-- **Step 5.** Let `x` have degree `4` and be nonadjacent to the
vertices `a, b`, among eight vertices `x, y, a, b` and four more. If `x, y` lie in three common
facets, then `[x, y]` is an edge. Otherwise `N(x)` is the set `Y` of the four other vertices; each
of the three facets contains three of them (`natCard_facets_mem_eq_four_of_degree_four`), so
they have a common vertex `z ∈ Y`, and `x, y, z` are three common vertices of three distinct
facets, against `ncard_extremePoints_inter_inter_le_two`. -/
private theorem isEdge_of_three_common (hn8 : (V X).ncard = 8) {x y a b : E}
    (hx : x ∈ V X) (hy : y ∈ V X) (ha : a ∈ V X) (hb : b ∈ V X)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hdeg : Nat.card {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)} = 4)
    (hna : ¬ IsEdge X x a) (hnb : ¬ IsEdge X x b)
    (h3 : (facetsAt X x ∩ facetsAt X y).ncard = 3) : IsEdge X x y := by
  by_contra hnxy
  have hVf := hX.extremePoints_finite
  set N : Set E := {w | IsEdge X x w} with hN
  set Y : Set E := V X \ {x, y, a, b} with hYdef
  have hYf : Y.Finite := hVf.sdiff
  have h4s : ({x, y, a, b} : Set E).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxa, hxb]),
      Set.ncard_insert_of_notMem (by simp [hya, hyb]), Set.ncard_pair hab]
  have hY : Y.ncard = 4 := by
    have hsub : ({x, y, a, b} : Set E) ⊆ V X := by
      intro w hw
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    rw [hYdef, Set.ncard_sdiff hsub (Set.toFinite _), hn8, h4s]
  have hNcard : N.ncard = 4 := (natCard_edges_mem_eq_ncard_isEdge hX hx).symm.trans hdeg
  have hNY : N ⊆ Y := by
    intro w hw
    refine ⟨hw.mem_extremePoints_right, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨(isEdge_iff_isFaceOf_segment.1 hw).1.symm, ?_, ?_, ?_⟩
    · rintro rfl; exact hnxy hw
    · rintro rfl; exact hna hw
    · rintro rfl; exact hnb hw
  have hNeq : N = Y := Set.eq_of_subset_of_ncard_le hNY (by rw [hNcard, hY]) hYf
  obtain ⟨G₁, G₂, G₃, h12, h13, h23, hset⟩ := Set.ncard_eq_three.1 h3
  have hmem : ∀ G ∈ ({G₁, G₂, G₃} : Set (Face X)), G.rank = 4 ∧ x ∈ (G : Set E) ∧
      y ∈ (G : Set E) := fun G hG ↦ by
    rw [← hset] at hG
    exact ⟨hG.1.1, hG.1.2, hG.2.2⟩
  have hT : ∀ G ∈ ({G₁, G₂, G₃} : Set (Face X)), N ∩ V (G : Set E) ⊆ Y ∧
      (N ∩ V (G : Set E)).ncard = 3 := fun G hG ↦
    ⟨hNeq ▸ inter_subset_left,
      (natCard_facets_mem_eq_four_of_degree_four hX h4 hx hdeg).2 G (hmem G hG).1 (hmem G hG).2.1⟩
  obtain ⟨z, hzY, hz₁, hz₂, hz₃⟩ := exists_mem_inter_of_ncard hYf hY
    (hT G₁ (by simp)).1 (hT G₂ (by simp)).1 (hT G₃ (by simp)).1
    (hT G₁ (by simp)).2 (hT G₂ (by simp)).2 (hT G₃ (by simp)).2
  have hzx : z ≠ x := fun h ↦ hzY.2 (by simp [h])
  have hzy : z ≠ y := fun h ↦ hzY.2 (by simp [h])
  have hvert : ∀ G ∈ ({G₁, G₂, G₃} : Set (Face X)), x ∈ V (G : Set E) ∧ y ∈ V (G : Set E) :=
    fun G hG ↦ ⟨G.isFaceOf.extremePoints_eq.ge ⟨(hmem G hG).2.1, hx⟩,
      G.isFaceOf.extremePoints_eq.ge ⟨(hmem G hG).2.2, hy⟩⟩
  have hsub : ({x, y, z} : Set E) ⊆
      V (G₁ : Set E) ∩ V (G₂ : Set E) ∩ V (G₃ : Set E) := by
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨⟨(hvert G₁ (by simp)).1, (hvert G₂ (by simp)).1⟩, (hvert G₃ (by simp)).1⟩
    · exact ⟨⟨(hvert G₁ (by simp)).2, (hvert G₂ (by simp)).2⟩, (hvert G₃ (by simp)).2⟩
    · exact ⟨⟨hz₁.2, hz₂.2⟩, hz₃.2⟩
  have hfin : (V (G₁ : Set E) ∩ V (G₂ : Set E) ∩ V (G₃ : Set E)).Finite :=
    ((G₃.isFaceOf.polytopeSet hX).extremePoints_finite).subset inter_subset_right
  have hle := Set.ncard_le_ncard hsub hfin
  have h3' : ({x, y, z} : Set E).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, Ne.symm hzx]), Set.ncard_pair (Ne.symm hzy)]
  have hbound := hX.ncard_extremePoints_inter_inter_le_two h4 (hmem G₁ (by simp)).1
    (hmem G₂ (by simp)).1 (hmem G₃ (by simp)).1 h12 h13 h23
  omega

/-! ### The crossing -/

include hX in
omit h4 [FiniteDimensional ℝ E] in
/-- With four facets through each of `x, x', y`, the four crossing counts satisfy
`k + |Φ(x) ∩ Φ(y')| = k + |Φ(x') ∩ Φ(y)| = |Φ(x') ∩ Φ(y)| + |Φ(x') ∩ Φ(y')| = 4`, where
`k = |Φ(x) ∩ Φ(y)|`. -/
private theorem ncard_inter_sums {x x' y y' : E}
    (hpx : ∀ G : Face X, G.rank = 4 → (x ∈ (G : Set E) ↔ x' ∉ (G : Set E)))
    (hpy : ∀ G : Face X, G.rank = 4 → (y ∈ (G : Set E) ↔ y' ∉ (G : Set E)))
    (fx : (facetsAt X x).ncard = 4) (fx' : (facetsAt X x').ncard = 4)
    (fy : (facetsAt X y).ncard = 4) :
    (facetsAt X x ∩ facetsAt X y).ncard + (facetsAt X x ∩ facetsAt X y').ncard = 4 ∧
      (facetsAt X x ∩ facetsAt X y).ncard + (facetsAt X x' ∩ facetsAt X y).ncard = 4 ∧
      (facetsAt X x' ∩ facetsAt X y).ncard + (facetsAt X x' ∩ facetsAt X y').ncard = 4 := by
  have e1 := ncard_inter_add_ncard_inter hX hpy x
  have e2 := ncard_inter_add_ncard_inter hX hpx y
  have e3 := ncard_inter_add_ncard_inter hX hpy x'
  rw [inter_comm (facetsAt X y) (facetsAt X x), inter_comm (facetsAt X y) (facetsAt X x')] at e2
  exact ⟨by omega, by omega, by omega⟩

include hX h4 in
omit [FiniteDimensional ℝ E] in
/-- **Steps 4-5, `k = 3`.** If `|Φ(x) ∩ Φ(y)| = 3`, then
`|Φ(x) ∩ Φ(y')| = |Φ(x') ∩ Φ(y)| = 1` give the nonedges `x y'`, `x' y`, the partners are
nonadjacent, and `x ∼ y`, `x' ∼ y'` by Step 5. -/
private theorem edges_of_three_common (hn8 : (V X).ncard = 8) {x x' y y' : E}
    (hx : x ∈ V X) (hx' : x' ∈ V X) (hy : y ∈ V X) (hy' : y' ∈ V X)
    (hpx : ∀ G : Face X, G.rank = 4 → (x ∈ (G : Set E) ↔ x' ∉ (G : Set E)))
    (hpy : ∀ G : Face X, G.rank = 4 → (y ∈ (G : Set E) ↔ y' ∉ (G : Set E)))
    (hxx' : x ≠ x') (hxy : x ≠ y) (hxy' : x ≠ y') (hx'y : x' ≠ y) (hx'y' : x' ≠ y')
    (hyy' : y ≠ y')
    (fx : (facetsAt X x).ncard = 4) (fx' : (facetsAt X x').ncard = 4)
    (fy : (facetsAt X y).ncard = 4)
    (dx : Nat.card {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)} = 4)
    (dx' : Nat.card {K : Face X // K.rank = 2 ∧ x' ∈ (K : Set E)} = 4)
    (hk : (facetsAt X x ∩ facetsAt X y).ncard = 3) :
    IsEdge X x y ∧ IsEdge X x' y' ∧ ¬ IsEdge X x y' ∧ ¬ IsEdge X x' y := by
  obtain ⟨e1, e2, e3⟩ := ncard_inter_sums hX hpx hpy fx fx' fy
  have c1: (facetsAt X x ∩ facetsAt X y').ncard = 1 := by omega
  have c2 : (facetsAt X x' ∩ facetsAt X y).ncard = 1 := by omega
  have c3 : (facetsAt X x' ∩ facetsAt X y').ncard = 3 := by omega
  have n₀ : ¬ IsEdge X x x' := not_isEdge_of_ncard_inter_le hX h4
    (by rw [ncard_inter_partner hX hpx]; omega)
  have n₁ : ¬ IsEdge X x y' := not_isEdge_of_ncard_inter_le hX h4 (by omega)
  have n₂ : ¬ IsEdge X x' y := not_isEdge_of_ncard_inter_le hX h4 (by omega)
  refine ⟨isEdge_of_three_common hX h4 hn8 hx hy hx' hy' hxy hxx' hxy' (Ne.symm hx'y)
    hyy' hx'y' dx n₀ n₁ hk, ?_, n₁, n₂⟩
  exact isEdge_of_three_common hX h4 hn8 hx' hy' hx hy hx'y' (Ne.symm hxx') hx'y
    (Ne.symm hxy') (Ne.symm hyy') hxy dx' (fun h ↦ n₀ h.symm) n₂ c3

omit [FiniteDimensional ℝ E] in
private theorem natCard_facets_inter (u v : E) :
    Nat.card {G : Face X // G.rank = 4 ∧ u ∈ (G : Set E) ∧ v ∈ (G : Set E)} =
      (facetsAt X u ∩ facetsAt X v).ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ by
    simp only [facetsAt, mem_inter_iff, mem_ofPred_eq]
    tauto)

variable (hn8 : (extremePoints ℝ X).ncard = 8) (h20 : Nat.card {K : Face X // K.rank = 2} = 20)
  (hf8 : Nat.card {K : Face X // K.rank = 4} = 8)
  (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5)

include hX h4 hn8 h20 hf8 hcap in
omit [FiniteDimensional ℝ E] in
/-- **(a), the crossing and the cross edges** (Steps 3-5,
read on `F`): a four-polytope `X` with `f₀ = 8`, `f₁ = 20`, `f₃ = 8` and every facet with at most
five vertices has four distinct vertices `x, x', y, y'` as in
`exists_noncofacial_pairs_of_zeroSquare` (every facet contains exactly one of `x, x'` and exactly
one of `y, y'`) such that each of them has degree `4`, `x, y` lie in exactly three common facets,
`[x, y]` and `[x', y']` are edges, and `x y'`, `x' y` are not. The crossing number
`k = |Φ(x) ∩ Φ(y)|` is `1` or `3` (`k = 0, 4` identify two vertices, `k = 2` makes every facet
nontetrahedral), and `k = 1` is turned into `k = 3` by exchanging `y` and `y'`. -/
theorem exists_crossing_of_zeroSquare :
    ∃ x x' y y' : E, [x, x', y, y'].Nodup ∧ x ∈ extremePoints ℝ X ∧
      x' ∈ extremePoints ℝ X ∧ y ∈ extremePoints ℝ X ∧ y' ∈ extremePoints ℝ X ∧
      (∀ G : Face X, G.rank = 4 →
        (x ∈ (G : Set E) ↔ x' ∉ (G : Set E)) ∧ (y ∈ (G : Set E) ↔ y' ∉ (G : Set E))) ∧
      (∀ t ∈ ({x, x', y, y'} : Set E),
        Nat.card {K : Face X // K.rank = 2 ∧ t ∈ (K : Set E)} = 4) ∧
      Nat.card {G : Face X // G.rank = 4 ∧ x ∈ (G : Set E) ∧ y ∈ (G : Set E)} = 3 ∧
      IsEdge X x y ∧ IsEdge X x' y' ∧ ¬ IsEdge X x y' ∧ ¬ IsEdge X x' y := by
  obtain ⟨x, x', y, y', hnd, hx, hx', hy, hy', hpart⟩ :=
    exists_noncofacial_pairs_of_zeroSquare hX h4 hn8 h20 hf8 hcap
  have hpx : ∀ G : Face X, G.rank = 4 → (x ∈ (G : Set E) ↔ x' ∉ (G : Set E)) :=
    fun G hG ↦ (hpart G hG).1
  have hpy : ∀ G : Face X, G.rank = 4 → (y ∈ (G : Set E) ↔ y' ∉ (G : Set E)) :=
    fun G hG ↦ (hpart G hG).2
  have hpx' : ∀ G : Face X, G.rank = 4 → (x' ∈ (G : Set E) ↔ x ∉ (G : Set E)) :=
    fun G hG ↦ by have := hpx G hG; tauto
  have hpy' : ∀ G : Face X, G.rank = 4 → (y' ∈ (G : Set E) ↔ y ∉ (G : Set E)) :=
    fun G hG ↦ by have := hpy G hG; tauto
  have hd : x ≠ x' ∧ x ≠ y ∧ x ≠ y' ∧ x' ≠ y ∧ x' ≠ y' ∧ y ≠ y' := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  obtain ⟨hxx', hxy, hxy', hx'y, hx'y', hyy'⟩ := hd
  obtain ⟨fx, dx⟩ := degree_eq_four hX h4 hf8 hx hx' hpx
  obtain ⟨fx', dx'⟩ := degree_eq_four hX h4 hf8 hx' hx hpx'
  obtain ⟨fy, dy⟩ := degree_eq_four hX h4 hf8 hy hy' hpy
  obtain ⟨fy', dy'⟩ := degree_eq_four hX h4 hf8 hy' hy hpy'
  obtain ⟨s1, s2, s3⟩ := ncard_inter_sums hX hpx hpy fx fx' fy
  have hfin := finite_facetsAt hX
  have hk : (facetsAt X x ∩ facetsAt X y).ncard = 1 ∨
      (facetsAt X x ∩ facetsAt X y).ncard = 3 := by
    by_contra hk
    have hk' : (facetsAt X x ∩ facetsAt X y).ncard = 0 ∨
        (facetsAt X x ∩ facetsAt X y).ncard = 2 ∨ (facetsAt X x ∩ facetsAt X y).ncard = 4 := by
      omega
    rcases hk' with h0 | h2 | h4'
    · exact hxy' (eq_of_inter_eq_empty hX h4 hx hy' hpy'
        ((Set.ncard_eq_zero (hfin _)).1 h0))
    · exact false_of_pairwise_nonadjacent hX h4 hn8 h20 hf8 hcap hx hx' hy hy' hpx hpy hxy hxy'
        hx'y hx'y'
        (not_isEdge_of_ncard_inter_le hX h4 (by omega))
        (not_isEdge_of_ncard_inter_le hX h4 (by omega))
        (not_isEdge_of_ncard_inter_le hX h4 (by omega))
        (not_isEdge_of_ncard_inter_le hX h4 (by omega))
    · exact hxy (eq_of_inter_eq_empty hX h4 hx hy hpy
        ((Set.ncard_eq_zero (hfin _)).1 (by omega)))
  have hdegall : ∀ t ∈ ({x, x', y, y'} : Set E),
      Nat.card {K : Face X // K.rank = 2 ∧ t ∈ (K : Set E)} = 4 := by
    intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  rcases hk with h1 | h3
  · -- `k = 1`: exchange `y` and `y'`
    obtain ⟨i1, i2, i3, i4⟩ := edges_of_three_common hX h4 hn8 hx hx' hy' hy hpx hpy' hxx' hxy'
      hxy hx'y' hx'y (Ne.symm hyy') fx fx' fy' dx dx' (by omega)
    refine ⟨x, x', y', y, ?_, hx, hx', hy', hy, fun G hG ↦ ⟨hpx G hG, hpy' G hG⟩, ?_, ?_,
      i1, i2, i3, i4⟩
    · simp [List.nodup_cons, hxx', hxy, hxy', hx'y, hx'y', Ne.symm hyy']
    · intro t ht
      exact hdegall t (by simp only [mem_insert_iff, mem_singleton_iff] at ht ⊢; tauto)
    · rw [natCard_facets_inter]
      omega
  · obtain ⟨i1, i2, i3, i4⟩ := edges_of_three_common hX h4 hn8 hx hx' hy hy' hpx hpy hxx' hxy
      hxy' hx'y hx'y' hyy' fx fx' fy dx dx' h3
    refine ⟨x, x', y, y', hnd, hx, hx', hy, hy', hpart, hdegall, ?_, i1, i2, i3, i4⟩
    rwa [natCard_facets_inter]

end PolytopeSet

end KalaiD5
