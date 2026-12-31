/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ZeroSquareCrossing
public import LeanPool.KalaiD5.LocalGeometry.ZeroSquarePolarFacets

/-!
# The incidence table at the zero square-cost floor

This is Steps 6-8 of the zero-square structure theorem (part (b)), used for the zero-square
antipodes bound, read on `F` itself (the source argument works on the polar `H = F°`).

Let `X` be a polytope of dimension `4` with `f₀ = 8`, `f₁ = 20`, `f₃ = 8` whose facets have at most
five vertices, and `x, x', y, y'` the vertices of `exists_crossing_of_zeroSquare`: every facet
contains exactly one of `x, x'` and exactly one of `y, y'`, the four have degree `4`,
`x ∼ y`, `x' ∼ y'`, `x ≁ y'`, `x' ≁ y`. Write `N(t)` for the set of neighbours of `t`.

* Step 6 (the facets `p`, `q`): the facet `p ∋ x` with `N(x) ∩ V(p) = N(x) \ {y}`
  (`existsUnique_facet_inter_neighbours_eq`) contains `y'`, not `x'`, and the three
  neighbours of `y'` other than `x'` (`natCard_facets_mem_eq_four_of_degree_four`); as
  `f₀(p) ≤ 5`, `N(x) \ {y} = V(p) \ {x, y'} = N(y') \ {x'}`. Likewise `N(y) \ {x} = N(x') \ {y'}`.
* Step 7 (`E_p ≠ E_q`): if `N(x) \ {y} = N(y) \ {x}`, a vertex `u` outside these and
  `x, x', y, y'` is adjacent to none of `x, x', y, y'`; a facet `G ∋ u` contains two of them, so
  `u` has at most two neighbours in `G`, against `finrank_le_natCard_edges_mem` in `G` with
  `isEdge_face_iff`. So the two sets meet in `{j₁, j₂}`: `N(x) = {y, s_p, j₁, j₂}`,
  `N(y) = {x, s_q, j₁, j₂}`, `N(y') = {x', s_p, j₁, j₂}`, `N(x') = {y', s_q, j₁, j₂}`.
* Step 8 (the table): with the vertices enumerated `x, y, y', x', s_p, s_q, j₁, j₂ ↦ 0, …, 7`, the
  vertex set of a facet `G` is a set of labels with at most five members, one of `0, 3`, one of
  `1, 2`, and three neighbours of each of `x, y, y', x'` it contains
  (`natCard_facets_mem_eq_four_of_degree_four`). The finite lemma `exists_facetPattern_eq`
  (`decide`) shows that these are the eight vertex sets of `p, q, a₁, a₂, a₃, b₁, b₂, b₃` in the
  table. A facet is determined by its vertices (`PolytopeSet.eq_of_extremePoints_eq`) and
  there are eight facets, so each of the eight sets is the vertex set of exactly one facet; this
  is the labelling `τ := ![p, q, a₁, a₂, a₃, b₁, b₂, b₃]`, and the rows of the table are the
  members of `zeroSquarePolarFacets` (`decide`).

This route reaches the vertex sets without the facet kinds: Step 6 uses the cap `f₀(p) ≤ 5` in
place of the apex pairs of `p, q` (`exists_apexPair_of_bipyramid`), and Step 8 classifies the
facets through the four neighbour sets in place of the maps `G ↦ n_G(t)` and the count of
tetrahedra. The kinds are then read off the table and are not needed here.

All counts are `Set.ncard`s, `Finset.card`s or `Nat.card`s, compared in `ℕ` without subtraction.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]


/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

/-! ### The finite part -/

/-- The vertex sets of the facets `p, q, a₁, a₂, a₃, b₁, b₂, b₃` of the zero-square structure
theorem
(b), with the vertices `x, y, y', x', s_p, s_q, j₁, j₂` written `0, …, 7`. -/
private def facetPattern : Fin 8 → Finset (Fin 8) :=
  ![{0, 2, 4, 6, 7}, {1, 3, 5, 6, 7}, {0, 1, 4, 5, 6}, {0, 1, 4, 5, 7}, {0, 1, 6, 7},
    {2, 3, 4, 5, 6}, {2, 3, 4, 5, 7}, {2, 3, 6, 7}]

/-- **Step 8, finite part.** A set of labels with at most five members, containing exactly one of
`0, 3` and exactly one of `1, 2`, and exactly three of the neighbours `{1, 4, 6, 7}`,
`{0, 5, 6, 7}`, `{3, 4, 6, 7}`, `{2, 5, 6, 7}` of each of `0, 1, 2, 3` it contains, is one of the
eight vertex sets of the table. -/
private theorem exists_facetPattern_eq : ∀ S : Finset (Fin 8), S.card ≤ 5 →
    (0 ∈ S ↔ 3 ∉ S) → (1 ∈ S ↔ 2 ∉ S) → (0 ∈ S → ({1, 4, 6, 7} ∩ S).card = 3) →
    (1 ∈ S → ({0, 5, 6, 7} ∩ S).card = 3) → (2 ∈ S → ({3, 4, 6, 7} ∩ S).card = 3) →
    (3 ∈ S → ({2, 5, 6, 7} ∩ S).card = 3) → ∃ i, facetPattern i = S := by
  decide +kernel

/-- The rows of the table (for each vertex, the labels of the facets containing it) are the
members of `zeroSquarePolarFacets`. -/
private theorem mem_zeroSquarePolarFacets_iff : ∀ s : Finset (Fin 8),
    s ∈ zeroSquarePolarFacets ↔ ∃ k : Fin 8, ∀ i, i ∈ s ↔ k ∈ facetPattern i := by
  decide +kernel

namespace PolytopeSet

variable {X : Set E}

/-! ### Neighbours in a facet -/

omit [FiniteDimensional ℝ E] in
/-- No vertex is its own neighbour. -/
private theorem not_isEdge_self (a : E) : ¬ IsEdge X a a := fun h ↦
  (isEdge_iff_isFaceOf_segment.1 h).1 rfl

omit [FiniteDimensional ℝ E] in
private theorem finite_neighbours (hX : PolytopeSet X) (a : E) : {w | IsEdge X a w}.Finite :=
  hX.extremePoints_finite.subset fun _ hw ↦ IsEdge.mem_extremePoints_right hw

omit [FiniteDimensional ℝ E] in
/-- A vertex `u` of a facet `G` of a four-polytope has at least three neighbours in `G`:
`finrank_le_natCard_edges_mem` in the three-polytope `G`, whose edges at `u` are the edges of
`X` at `u` between vertices of `G` (`isEdge_face_iff`). -/
private theorem three_le_ncard_neighbours_inter (hX : PolytopeSet X) {G : Face X}
    (hG : G.rank = 4) {u : E} (hu : u ∈ V X) (huG : u ∈ (G : Set E)) :
    3 ≤ ({w | IsEdge X u w} ∩ V (G : Set E)).ncard := by
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have h3 := Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG
  have hu' : u ∈ V (G : Set E) := G.isFaceOf.extremePoints_eq.ge ⟨huG, hu⟩
  have heq : {w | IsEdge (G : Set E) u w} = {w | IsEdge X u w} ∩ V (G : Set E) := by
    ext w
    refine ⟨fun h ↦ ?_, fun ⟨h, hw⟩ ↦ (isEdge_face_iff G huG (extremePoints_subset hw)).2 h⟩
    have hw : w ∈ V (G : Set E) := IsEdge.mem_extremePoints_right h
    exact ⟨(isEdge_face_iff G huG (extremePoints_subset hw)).1 h, hw⟩
  have := hGp.finrank_le_natCard_edges_mem hu'
  rwa [h3, hGp.natCard_edges_mem_eq_ncard_isEdge hu', heq] at this

omit [FiniteDimensional ℝ E] in
/-- If every facet contains exactly one of `a, b`, they are not adjacent: an edge lies in a facet
(`three_le_natCard_facets_supset_edge`). -/
private theorem not_isEdge_of_forall_facet (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {a b : E}
    (hab : ∀ G : Face X, G.rank = 4 → (a ∈ (G : Set E) ↔ b ∉ (G : Set E))) :
    ¬ IsEdge X a b := fun h ↦ by
  have h3 := hX.three_le_natCard_facets_supset_edge h4 h
  obtain ⟨⟨G, hG, hs⟩⟩ := (Nat.card_pos_iff.1 (lt_of_lt_of_le (by norm_num) h3)).1
  exact (hab G hG).1 (hs (left_mem_segment ℝ a b)) (hs (right_mem_segment ℝ a b))

omit [FiniteDimensional ℝ E] in
/-- A vertex `a` of degree `4` has three neighbours other than a neighbour `b`. -/
private theorem ncard_neighbours_sdiff (hX : PolytopeSet X) {a b : E} (ha : a ∈ V X)
    (da : Nat.card {K : Face X // K.rank = 2 ∧ a ∈ (K : Set E)} = 4) (hab : IsEdge X a b) :
    ({w | IsEdge X a w} \ {b}).ncard = 3 := by
  have h1 := Set.ncard_sdiff_singleton_add_one (show b ∈ {w | IsEdge X a w} from hab)
    (finite_neighbours hX a)
  have h2 := (natCard_edges_mem_eq_ncard_isEdge hX ha).symm.trans da
  omega

/-! ### Step 6: the facets `p` and `q` -/

omit [FiniteDimensional ℝ E] in
/-- **Step 6.** Let `a, d` be nonadjacent vertices of degree `4`,
`b` a neighbour of `a` and `c` one of `d`, such that every facet contains exactly one of `b, d`
and exactly one of `a, c`. The facet `p ∋ a` with `N(a) ∩ V(p) = N(a) \ {b}`
(`existsUnique_facet_inter_neighbours_eq`) avoids `b`, so it contains `d` and avoids `c`; it
contains the three neighbours of `d` other than `c` (`natCard_facets_mem_eq_four_of_degree_four`).
With at most five vertices, `p` has `N(a) \ {b} = V(p) \ {a, d} = N(d) \ {c}`. -/
private theorem neighbours_sdiff_eq (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5) {a b c d : E}
    (ha : a ∈ V X) (hb : b ∈ V X) (hd : d ∈ V X)
    (da : Nat.card {K : Face X // K.rank = 2 ∧ a ∈ (K : Set E)} = 4)
    (dd : Nat.card {K : Face X // K.rank = 2 ∧ d ∈ (K : Set E)} = 4)
    (hab : IsEdge X a b) (hdc : IsEdge X d c) (had : ¬ IsEdge X a d) (had' : a ≠ d)
    (hbd : ∀ G : Face X, G.rank = 4 → (b ∈ (G : Set E) ↔ d ∉ (G : Set E)))
    (hac : ∀ G : Face X, G.rank = 4 → (a ∈ (G : Set E) ↔ c ∉ (G : Set E))) :
    {w | IsEdge X a w} \ {b} = {w | IsEdge X d w} \ {c} := by
  have hNa := ncard_neighbours_sdiff hX ha da hab
  have hNd := ncard_neighbours_sdiff hX hd dd hdc
  obtain ⟨p, ⟨hp, hap, hpT⟩, -⟩ :=
    existsUnique_facet_inter_neighbours_eq hX h4 ha da sdiff_subset hNa
  have hVp : V (p : Set E) = (p : Set E) ∩ V X := p.isFaceOf.extremePoints_eq
  have hbp : b ∉ (p : Set E) := fun h ↦ by
    have : b ∈ {w | IsEdge X a w} ∩ V (p : Set E) := ⟨hab, hVp.ge ⟨h, hb⟩⟩
    rw [hpT] at this
    exact this.2 rfl
  have hdp : d ∈ (p : Set E) := by_contra fun h ↦ hbp ((hbd p hp).2 h)
  have hcp : c ∉ (p : Set E) := (hac p hp).1 hap
  have hdT : {w | IsEdge X d w} ∩ V (p : Set E) = {w | IsEdge X d w} \ {c} :=
    Set.eq_of_subset_of_ncard_le
      (fun w hw ↦ ⟨hw.1, fun h ↦ hcp ((Set.mem_singleton_iff.1 h) ▸ extremePoints_subset hw.2)⟩)
      (by rw [hNd, (natCard_facets_mem_eq_four_of_degree_four hX h4 hd dd).2 p hp hdp])
      (finite_neighbours hX d).sdiff
  have hfin : (V (p : Set E)).Finite := (p.isFaceOf.polytopeSet hX).extremePoints_finite
  have hadV : ({a, d} : Set E) ⊆ V (p : Set E) := by
    rintro w (rfl | rfl)
    exacts [hVp.ge ⟨hap, ha⟩, hVp.ge ⟨hdp, hd⟩]
  have hR : (V (p : Set E) \ {a, d}).ncard ≤ 3 := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset hadV hfin
    have h2 := Set.ncard_pair had'
    have h3 := hcap p hp
    omega
  -- both sets are three-element subsets of `V(p) \ {a, d}`
  have e₁ : {w | IsEdge X a w} \ {b} = V (p : Set E) \ {a, d} := by
    refine Set.eq_of_subset_of_ncard_le (fun w hw ↦ ⟨?_, ?_⟩) (by omega) hfin.sdiff
    · rw [← hpT] at hw
      exact hw.2
    · rintro (rfl | rfl)
      exacts [not_isEdge_self w hw.1, had hw.1]
  have e₂ : {w | IsEdge X d w} \ {c} = V (p : Set E) \ {a, d} := by
    refine Set.eq_of_subset_of_ncard_le (fun w hw ↦ ⟨?_, ?_⟩) (by omega) hfin.sdiff
    · rw [← hdT] at hw
      exact hw.2
    · rintro (rfl | rfl)
      exacts [had hw.1.symm, not_isEdge_self w hw.1]
  rw [e₁, e₂]

/-! ### Step 7: `E_p ≠ E_q` -/

omit [FiniteDimensional ℝ E] in
/-- **Step 7.** In the setting of `exists_crossing_of_zeroSquare`, `N(x) \ {y} ≠ N(y) \ {x}`.
Otherwise the four sets `N(t)` minus the cross neighbour are one three-element set `Z`
(Step 6), and a vertex `u` outside `Z` and `x, x', y, y'` is adjacent to none of `x, x', y, y'`. A
facet `G ∋ u` contains one of `x, x'` and one of `y, y'`, so `u` has at most `5 - 3` neighbours in
`G`, against `three_le_ncard_neighbours_inter`. -/
private theorem neighbours_sdiff_ne (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hn8 : (V X).ncard = 8) (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5)
    {x x' y y' : E} (hx : x ∈ V X) (hx' : x' ∈ V X) (hy : y ∈ V X) (hy' : y' ∈ V X)
    (hpx : ∀ G : Face X, G.rank = 4 → (x ∈ (G : Set E) ↔ x' ∉ (G : Set E)))
    (hpy : ∀ G : Face X, G.rank = 4 → (y ∈ (G : Set E) ↔ y' ∉ (G : Set E)))
    (hxy : x ≠ y) (hxy' : x ≠ y') (hx'y : x' ≠ y) (hx'y' : x' ≠ y')
    (h3 : ({w | IsEdge X x w} \ {y}).ncard = 3)
    (e₁ : {w | IsEdge X x w} \ {y} = {w | IsEdge X y' w} \ {x'})
    (e₂ : {w | IsEdge X y w} \ {x} = {w | IsEdge X x' w} \ {y'}) :
    {w | IsEdge X x w} \ {y} ≠ {w | IsEdge X y w} \ {x} := by
  intro e
  have hlt : (({x, x', y, y'} : Set E) ∪ ({w | IsEdge X x w} \ {y})).ncard < (V X).ncard := by
    have a₁ := Set.ncard_union_le ({x, x', y, y'} : Set E) ({w | IsEdge X x w} \ {y})
    have a₂ := Set.ncard_insert_le x ({x', y, y'} : Set E)
    have a₃ := Set.ncard_insert_le x' ({y, y'} : Set E)
    have a₄ := Set.ncard_insert_le y ({y'} : Set E)
    rw [Set.ncard_singleton] at a₄
    omega
  obtain ⟨u, hu, hun⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    ((Set.toFinite _).union (finite_neighbours hX x).sdiff)
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hun
  obtain ⟨⟨hux, hux', huy, huy'⟩, huZ⟩ := hun
  have n₁ : ¬ IsEdge X u x := fun h ↦ huZ ⟨h.symm, huy⟩
  have n₂ : ¬ IsEdge X u y := fun h ↦ huZ (by rw [e]; exact ⟨h.symm, hux⟩)
  have n₃ : ¬ IsEdge X u y' := fun h ↦ huZ (by rw [e₁]; exact ⟨h.symm, hux'⟩)
  have n₄ : ¬ IsEdge X u x' := fun h ↦ huZ (by rw [e, e₂]; exact ⟨h.symm, huy'⟩)
  have hG := hX.finrank_le_natCard_facets_mem hu
  rw [h4] at hG
  obtain ⟨⟨G, hG4, huG⟩⟩ := (Nat.card_pos_iff.1 (lt_of_lt_of_le (by norm_num) hG)).1
  obtain ⟨t₁, ht₁G, ht₁, hut₁⟩ : ∃ t, t ∈ (G : Set E) ∧ (t = x ∨ t = x') ∧ ¬ IsEdge X u t := by
    by_cases h : x ∈ (G : Set E)
    · exact ⟨x, h, Or.inl rfl, n₁⟩
    · exact ⟨x', by_contra fun h' ↦ h ((hpx G hG4).2 h'), Or.inr rfl, n₄⟩
  obtain ⟨t₂, ht₂G, ht₂, hut₂⟩ : ∃ t, t ∈ (G : Set E) ∧ (t = y ∨ t = y') ∧ ¬ IsEdge X u t := by
    by_cases h : y ∈ (G : Set E)
    · exact ⟨y, h, Or.inl rfl, n₂⟩
    · exact ⟨y', by_contra fun h' ↦ h ((hpy G hG4).2 h'), Or.inr rfl, n₃⟩
  have hVG : V (G : Set E) = (G : Set E) ∩ V X := G.isFaceOf.extremePoints_eq
  have hmem : ∀ t, t ∈ (G : Set E) → t ∈ V X → t ∈ V (G : Set E) := fun t ht htV ↦
    hVG.ge ⟨ht, htV⟩
  have ht₁V : t₁ ∈ V X := by rcases ht₁ with rfl | rfl <;> assumption
  have ht₂V : t₂ ∈ V X := by rcases ht₂ with rfl | rfl <;> assumption
  have hsub : ({u, t₁, t₂} : Set E) ⊆ V (G : Set E) := by
    rintro w (rfl | rfl | rfl)
    exacts [hmem _ huG hu, hmem _ ht₁G ht₁V, hmem _ ht₂G ht₂V]
  have hut₁' : u ≠ t₁ := by rcases ht₁ with rfl | rfl <;> assumption
  have hut₂' : u ≠ t₂ := by rcases ht₂ with rfl | rfl <;> assumption
  have ht₁₂ : t₁ ≠ t₂ := by rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> assumption
  have hc3 : ({u, t₁, t₂} : Set E).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hut₁', hut₂']), Set.ncard_pair ht₁₂]
  have hfin : (V (G : Set E)).Finite := (G.isFaceOf.polytopeSet hX).extremePoints_finite
  have hle : {w | IsEdge X u w} ∩ V (G : Set E) ⊆ V (G : Set E) \ {u, t₁, t₂} := by
    rintro w ⟨hw, hwG⟩
    refine ⟨hwG, ?_⟩
    rintro (rfl | rfl | rfl)
    exacts [not_isEdge_self _ hw, hut₁ hw, hut₂ hw]
  have b₁ := Set.ncard_le_ncard hle hfin.sdiff
  have b₂ := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  have b₃ := three_le_ncard_neighbours_inter hX hG4 hu huG
  have b₄ := hcap G hG4
  omega

omit [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] in
/-- If `b ∈ A`, `A \ {b} = B`, `B \ C = {s}` and `B ∩ C = {j₁, j₂}`, then `A = {b, s, j₁, j₂}`. -/
private theorem eq_insert_of_sdiff_eq {A B C : Set E} {b s j₁ j₂ : E} (hb : b ∈ A)
    (hAB : A \ {b} = B) (hs : B \ C = {s}) (hj : B ∩ C = {j₁, j₂}) : A = {b, s, j₁, j₂} := by
  rw [← Set.insert_eq_of_mem hb, ← Set.insert_sdiff_singleton, hAB, ← Set.sdiff_union_inter B C,
    hs, hj, Set.singleton_union]

/-! ### Step 8: the table -/

omit [FiniteDimensional ℝ E] in
/-- Through an enumeration `w` of vertices, `w(T) ∩ V(G)` corresponds to `T ∩ S`, where `S` is the
set of labels of the vertices in `G`. -/
private theorem ncard_image_inter_eq_card {w : Fin 8 → E} (hw : Function.Injective w)
    (hwV : ∀ k, w k ∈ V X) {G : Face X} {S : Finset (Fin 8)}
    (hS : ∀ k, k ∈ S ↔ w k ∈ (G : Set E)) (T : Finset (Fin 8)) :
    (w '' ↑T ∩ V (G : Set E)).ncard = (T ∩ S).card := by
  have hVG : V (G : Set E) = (G : Set E) ∩ V X := G.isFaceOf.extremePoints_eq
  have : w '' ↑T ∩ V (G : Set E) = w '' ↑(T ∩ S) := by
    rw [hVG]
    ext v
    simp only [mem_inter_iff, mem_image, Finset.coe_inter, Finset.mem_coe, hS]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hG, -⟩
      exact ⟨k, ⟨hk, hG⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hG⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, hG, hwV k⟩
  rw [this, Set.ncard_image_of_injective _ hw, Set.ncard_coe_finset]

omit [FiniteDimensional ℝ E] in
/-- **Step 8.** Let `w` enumerate the vertices of `X` as
`x, y, y', x', s_p, s_q, j₁, j₂`, where every facet contains exactly one of `x, x'` and exactly one
of `y, y'`, the vertices `x, y, y', x'` have degree `4`, and their neighbour sets are those of
Step 7. Then the labelling of the facets by `facetPattern` (through `exists_facetPattern_eq`,
`PolytopeSet.eq_of_extremePoints_eq` and the count of facets) gives the table. -/
private theorem exists_labelling_of_enumeration (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hf8 : Nat.card {K : Face X // K.rank = 4} = 8)
    (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5)
    {w : Fin 8 → E} (hw : Function.Injective w) (hwV : ∀ k, w k ∈ V X)
    (hVw : ∀ v ∈ V X, ∃ k, w k = v)
    (h03 : ∀ G : Face X, G.rank = 4 → (w 0 ∈ (G : Set E) ↔ w 3 ∉ (G : Set E)))
    (h12 : ∀ G : Face X, G.rank = 4 → (w 1 ∈ (G : Set E) ↔ w 2 ∉ (G : Set E)))
    (hdeg : ∀ t : Fin 8, t.val < 4 →
      Nat.card {K : Face X // K.rank = 2 ∧ w t ∈ (K : Set E)} = 4)
    (hN0 : {v | IsEdge X (w 0) v} = w '' ↑({1, 4, 6, 7} : Finset (Fin 8)))
    (hN1 : {v | IsEdge X (w 1) v} = w '' ↑({0, 5, 6, 7} : Finset (Fin 8)))
    (hN2 : {v | IsEdge X (w 2) v} = w '' ↑({3, 4, 6, 7} : Finset (Fin 8)))
    (hN3 : {v | IsEdge X (w 3) v} = w '' ↑({2, 5, 6, 7} : Finset (Fin 8))) :
    ∃ τ : Fin 8 → Face X, Function.Injective τ ∧ (∀ i, (τ i).rank = 4) ∧
      (∀ G : Face X, G.rank = 4 → ∃ i, τ i = G) ∧
      ∀ s : Finset (Fin 8), s ∈ zeroSquarePolarFacets ↔
        ∃ x ∈ extremePoints ℝ X, ∀ i, i ∈ s ↔ x ∈ (τ i : Set E) := by
  classical
  let S : Face X → Finset (Fin 8) := fun G ↦ Finset.univ.filter fun k ↦ w k ∈ (G : Set E)
  have hS : ∀ G k, k ∈ S G ↔ w k ∈ (G : Set E) := fun G k ↦ by simp [S]
  have hVG : ∀ G : Face X, V (G : Set E) = w '' ↑(S G) := fun G ↦ by
    have h : V (G : Set E) = (G : Set E) ∩ V X := G.isFaceOf.extremePoints_eq
    rw [h]
    ext v
    simp only [mem_inter_iff, mem_image, Finset.mem_coe, hS]
    constructor
    · rintro ⟨hvG, hv⟩
      obtain ⟨k, rfl⟩ := hVw v hv
      exact ⟨k, hvG, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, hwV k⟩
  have hpat : ∀ G : Face X, G.rank = 4 → ∃ i, facetPattern i = S G := by
    intro G hG
    have hnb : ∀ (t : Fin 8) (T : Finset (Fin 8)), t.val < 4 → {v | IsEdge X (w t) v} = w '' ↑T →
        t ∈ S G → (T ∩ S G).card = 3 := by
      intro t T ht hT htG
      rw [← ncard_image_inter_eq_card hw hwV (hS G), ← hT]
      exact (natCard_facets_mem_eq_four_of_degree_four hX h4 (hwV t) (hdeg t ht)).2 G hG
        ((hS G t).1 htG)
    refine exists_facetPattern_eq (S G) ?_ ?_ ?_ (hnb 0 _ (by decide) hN0)
      (hnb 1 _ (by decide) hN1) (hnb 2 _ (by decide) hN2) (hnb 3 _ (by decide) hN3)
    · have := hcap G hG
      rwa [hVG, Set.ncard_image_of_injective _ hw, Set.ncard_coe_finset] at this
    · rw [hS, hS]
      exact h03 G hG
    · rw [hS, hS]
      exact h12 G hG
  have hSinj : ∀ G G' : Face X, S G = S G' → G = G' := fun G G' h ↦
    SetLike.coe_injective ((G.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq
      (G'.isFaceOf.polytopeSet hX)
      (by change V (G : Set E) = V (G' : Set E); rw [hVG, hVG, h]))
  let f : {G : Face X // G.rank = 4} → Fin 8 := fun G ↦ (hpat G.val G.property).choose
  have hf : ∀ G, facetPattern (f G) = S G.val := fun G ↦ (hpat G.val G.property).choose_spec
  have hfinj : Function.Injective f := fun G G' h ↦
    Subtype.ext (hSinj _ _ (by rw [← hf, ← hf, h]))
  have hfbij : Function.Bijective f :=
    hfinj.bijective_of_nat_card_le (by rw [hf8, Nat.card_eq_fintype_card, Fintype.card_fin])
  let e := Equiv.ofBijective f hfbij
  have hτ : ∀ i, S (e.symm i).val = facetPattern i := fun i ↦ by
    rw [← hf, show f (e.symm i) = i from e.apply_symm_apply i]
  refine ⟨fun i ↦ (e.symm i).val, fun i j h ↦ e.symm.injective (Subtype.ext h),
    fun i ↦ (e.symm i).property, fun G hG ↦ ⟨e ⟨G, hG⟩, by simp⟩, fun s ↦ ?_⟩
  rw [mem_zeroSquarePolarFacets_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨w k, hwV k, fun i ↦ by rw [hk, ← hτ, hS]⟩
  · rintro ⟨v, hv, hvs⟩
    obtain ⟨k, rfl⟩ := hVw v hv
    exact ⟨k, fun i ↦ by rw [hvs, ← hS, hτ]⟩

/-! ### The incidence table -/

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (hn8 : (extremePoints ℝ X).ncard = 8) (h20 : Nat.card {K : Face X // K.rank = 2} = 20)
  (hf8 : Nat.card {K : Face X // K.rank = 4} = 8)
  (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5)

include hX h4 hn8 h20 hf8 hcap in
omit [FiniteDimensional ℝ E] in
/-- **(b), the incidence table** (Steps 6-8, read on
`F`): a four-polytope `X` with `f₀ = 8`, `f₁ = 20`, `f₃ = 8` and every facet with at most five
vertices has its eight facets labelled `τ = ![p, q, a₁, a₂, a₃, b₁, b₂, b₃]` so that, for every
vertex, the set of labels of the facets containing it is a member of `zeroSquarePolarFacets`, and
every member arises so. The vertex sets are `V(p) = x y' j₁ j₂ s_p`, `V(q) = y x' j₁ j₂ s_q`,
`V(aᵢ) = x y s_p s_q jᵢ`, `V(bᵢ) = x' y' s_p s_q jᵢ` (`i = 1, 2`), `V(a₃) = x y j₁ j₂`,
`V(b₃) = x' y' j₁ j₂`, with `x, x', y, y'` from `exists_crossing_of_zeroSquare`. -/
theorem exists_zeroSquarePolarFacets_labelling :
    ∃ τ : Fin 8 → Face X, Function.Injective τ ∧ (∀ i, (τ i).rank = 4) ∧
      (∀ G : Face X, G.rank = 4 → ∃ i, τ i = G) ∧
      ∀ s : Finset (Fin 8), s ∈ zeroSquarePolarFacets ↔
        ∃ x ∈ extremePoints ℝ X, ∀ i, i ∈ s ↔ x ∈ (τ i : Set E) := by
  obtain ⟨x, x', y, y', hnd, hx, hx', hy, hy', hpart, hdeg, -, exy, ex'y', nxy', nx'y⟩ :=
    exists_crossing_of_zeroSquare hX h4 hn8 h20 hf8 hcap
  have hpx : ∀ G : Face X, G.rank = 4 → (x ∈ (G : Set E) ↔ x' ∉ (G : Set E)) :=
    fun G hG ↦ (hpart G hG).1
  have hpy : ∀ G : Face X, G.rank = 4 → (y ∈ (G : Set E) ↔ y' ∉ (G : Set E)) :=
    fun G hG ↦ (hpart G hG).2
  obtain ⟨hxx', hxy, hxy', hx'y, hx'y', hyy'⟩ :
      x ≠ x' ∧ x ≠ y ∧ x ≠ y' ∧ x' ≠ y ∧ x' ≠ y' ∧ y ≠ y' := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  obtain ⟨dx, dx', dy, dy'⟩ := And.intro (hdeg x (by simp)) <| And.intro (hdeg x' (by simp)) <|
    And.intro (hdeg y (by simp)) (hdeg y' (by simp))
  have nxx' := not_isEdge_of_forall_facet hX h4 hpx
  have nyy' := not_isEdge_of_forall_facet hX h4 hpy
  -- Step 6: `N(x) \ {y} = N(y') \ {x'}` and `N(y) \ {x} = N(x') \ {y'}`
  have e₁ := neighbours_sdiff_eq hX h4 hcap hx hy hy' dx dy' exy ex'y'.symm nxy' hxy' hpy hpx
  have e₂ := neighbours_sdiff_eq hX h4 hcap hy hx hx' dy dx' exy.symm ex'y'
    (fun h ↦ nx'y h.symm) hx'y.symm hpx hpy
  have hYx3 := ncard_neighbours_sdiff hX hx dx exy
  have hYy3 := ncard_neighbours_sdiff hX hy dy exy.symm
  -- Step 7: `E_p ≠ E_q`
  have hne := neighbours_sdiff_ne hX h4 hn8 hcap hx hx' hy hy' hpx hpy hxy hxy' hx'y hx'y' hYx3
    e₁ e₂
  -- the names `s_p, s_q, j₁, j₂`
  set Yx := {w | IsEdge X x w} \ {y}
  set Yy := {w | IsEdge X y w} \ {x}
  have hfV := hX.extremePoints_finite
  have hY : (V X \ {x, x', y, y'}).ncard = 4 := by
    have hsub : ({x, x', y, y'} : Set E) ⊆ V X := by
      rintro w (rfl | rfl | rfl | rfl) <;> assumption
    have h4s : ({x, x', y, y'} : Set E).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hxx', hxy, hxy']),
        Set.ncard_insert_of_notMem (by simp [hx'y, hx'y']), Set.ncard_pair hyy']
    have := Set.ncard_sdiff_add_ncard_of_subset hsub hfV
    omega
  have hYxY : Yx ⊆ V X \ {x, x', y, y'} := by
    rintro w ⟨hw, hwy⟩
    refine ⟨hw.mem_extremePoints_right, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    exacts [not_isEdge_self _ hw, nxx' hw, hwy rfl, nxy' hw]
  have hYyY : Yy ⊆ V X \ {x, x', y, y'} := by
    rintro w ⟨hw, hwx⟩
    refine ⟨hw.mem_extremePoints_right, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    exacts [hwx rfl, nx'y hw.symm, not_isEdge_self _ hw, nyy' hw]
  have hfx : Yx.Finite := hfV.sdiff.subset hYxY
  have hfy : Yy.Finite := hfV.sdiff.subset hYyY
  -- `|Yx ∪ Yy| ≤ 4` and `Yx ≠ Yy` give `|Yx ∩ Yy| = 2`
  have hunion : (Yx ∪ Yy).ncard ≤ 4 :=
    (Set.ncard_le_ncard (union_subset hYxY hYyY) hfV.sdiff).trans hY.le
  have hsum := Set.ncard_union_add_ncard_inter Yx Yy hfx hfy
  have hle : (Yx ∩ Yy).ncard ≤ 3 := (Set.ncard_le_ncard inter_subset_left hfx).trans hYx3.le
  have hne3 : (Yx ∩ Yy).ncard ≠ 3 := fun h ↦ hne <|
    (Set.eq_of_subset_of_ncard_le inter_subset_left (by omega) hfx).symm.trans
      (Set.eq_of_subset_of_ncard_le inter_subset_right (by omega) hfy)
  have hj : (Yx ∩ Yy).ncard = 2 := by omega
  have hsp : (Yx \ Yy).ncard = 1 := by
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard Yx Yy hfx; omega
  have hsq : (Yy \ Yx).ncard = 1 := by
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard Yy Yx hfy; rw [inter_comm] at this; omega
  obtain ⟨sp, hsp'⟩ := Set.ncard_eq_one.1 hsp
  obtain ⟨sq, hsq'⟩ := Set.ncard_eq_one.1 hsq
  obtain ⟨j₁, j₂, hj₁₂, hj'⟩ := Set.ncard_eq_two.1 hj
  have hj'' : Yy ∩ Yx = {j₁, j₂} := by rw [inter_comm]; exact hj'
  have hspm : sp ∈ Yx \ Yy := hsp' ▸ mem_singleton sp
  have hsqm : sq ∈ Yy \ Yx := hsq' ▸ mem_singleton sq
  have hj₁m : j₁ ∈ Yx ∩ Yy := hj' ▸ by simp
  have hj₂m : j₂ ∈ Yx ∩ Yy := hj' ▸ by simp
  -- Step 7: the four neighbour sets
  have hNx : {w | IsEdge X x w} = {y, sp, j₁, j₂} := eq_insert_of_sdiff_eq exy rfl hsp' hj'
  have hNy : {w | IsEdge X y w} = {x, sq, j₁, j₂} :=
    eq_insert_of_sdiff_eq exy.symm rfl hsq' hj''
  have hNy' : {w | IsEdge X y' w} = {x', sp, j₁, j₂} :=
    eq_insert_of_sdiff_eq ex'y'.symm e₁.symm hsp' hj'
  have hNx' : {w | IsEdge X x' w} = {y', sq, j₁, j₂} :=
    eq_insert_of_sdiff_eq ex'y' e₂.symm hsq' hj''
  -- the enumeration `x, y, y', x', s_p, s_q, j₁, j₂`
  have hYne : ∀ u ∈ V X \ {x, x', y, y'}, u ≠ x ∧ u ≠ x' ∧ u ≠ y ∧ u ≠ y' := fun u hu ↦ by
    simpa only [mem_insert_iff, mem_singleton_iff, not_or] using hu.2
  obtain ⟨b₁, b₂, b₃, b₄⟩ := hYne sp (hYxY hspm.1)
  obtain ⟨c₁, c₂, c₃, c₄⟩ := hYne sq (hYyY hsqm.1)
  obtain ⟨d₁, d₂, d₃, d₄⟩ := hYne j₁ (hYxY hj₁m.1)
  obtain ⟨f₁, f₂, f₃, f₄⟩ := hYne j₂ (hYxY hj₂m.1)
  have a₁ : sp ≠ sq := fun h ↦ hspm.2 (h ▸ hsqm.1)
  have a₂ : sp ≠ j₁ := fun h ↦ hspm.2 (h ▸ hj₁m.2)
  have a₃ : sp ≠ j₂ := fun h ↦ hspm.2 (h ▸ hj₂m.2)
  have a₄ : sq ≠ j₁ := fun h ↦ hsqm.2 (h ▸ hj₁m.1)
  have a₅ : sq ≠ j₂ := fun h ↦ hsqm.2 (h ▸ hj₂m.1)
  have hnd8 : [x, y, y', x', sp, sq, j₁, j₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨hxy, hxy', hxx', b₁.symm, c₁.symm, d₁.symm, f₁.symm⟩,
      ⟨hyy', hx'y.symm, b₃.symm, c₃.symm, d₃.symm, f₃.symm⟩,
      ⟨hx'y'.symm, b₄.symm, c₄.symm, d₄.symm, f₄.symm⟩, ⟨b₂.symm, c₂.symm, d₂.symm, f₂.symm⟩,
      ⟨a₁, a₂, a₃⟩, ⟨a₄, a₅⟩, hj₁₂, not_false⟩
  set w : Fin 8 → E := ![x, y, y', x', sp, sq, j₁, j₂]
  have hwinj : Function.Injective w := by
    rw [← List.nodup_ofFn]
    simpa [w, List.ofFn_succ] using hnd8
  have hwV : ∀ k, w k ∈ V X := by
    intro k
    fin_cases k
    exacts [hx, hy, hy', hx', (hYxY hspm.1).1, (hYyY hsqm.1).1, (hYxY hj₁m.1).1,
      (hYxY hj₂m.1).1]
  have hrange : Set.range w = V X := by
    refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.2 hwV) ?_ hfV
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hwinj, Set.ncard_univ, hn8,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hVw : ∀ v ∈ V X, ∃ k, w k = v := fun v hv ↦ hrange.ge hv
  -- Step 8
  refine exists_labelling_of_enumeration hX h4 hf8 hcap hwinj hwV hVw hpx hpy ?_ ?_ ?_ ?_ ?_
  · intro t ht
    fin_cases t <;> simp only [w] <;> first | assumption | exact absurd ht (by decide)
  all_goals simp [w, Set.image_insert_eq, hNx, hNy, hNy', hNx']

end PolytopeSet

end KalaiD5
