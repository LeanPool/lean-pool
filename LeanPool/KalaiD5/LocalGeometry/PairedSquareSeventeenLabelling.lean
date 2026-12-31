/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.DegreeFourVertex
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareSeventeenNonEdges

/-!
# Two square pyramids on a common square base with seventeen edges: the labelling

Setting (PQ), as in `PairedSquareSeventeenNonEdges.lean`. Write `V(F)` for
`extremePoints ℝ (F : Set E)`. The public result is
`PolytopeSet.exists_pairedSquare_labelling_of_seventeen`: the seven vertices can be labelled
`0, 1, 2, 3, x, y, w ↦ 0, …, 6` so that `V(Q₁) = 0123x`, `V(Q₂) = 0123y`, the nonedges are exactly
`{0, 2}`, `{1, 3}`, `{0, w}`, `{1, w}`, and `0 3 x y w` are the vertices of a facet.

* Steps 0-3 (`exists_nonEdges_of_shared_base_of_seventeen`): `V(X) = V(C) ⊔ {x, y, w}`, `w` has
  exactly
  two non-neighbours `u₁ ≠ u₂`, every other nonedge lies in `V(C)`, and the facet `Z₀` of kind Z
  contains `x, y, w` and two vertices of `C`.
* Step 4: `deg w = 4` (`natCard_edges_mem_eq_ncard_isEdge`); a facet through `w` is not `Q₁`, `Q₂`,
  which are the facets of kind S, so it is a tetrahedron or of kind Z (`five_vertex_counts`); hence
  the neighbours of `w` are pairwise adjacent (`isEdge_of_isEdge_of_degree_four_of_mem`, from
  `existsUnique_facet_inter_neighbours_eq` and `exists_apexPair_of_bipyramid`). Every vertex of
  the square `C` has exactly one non-neighbour in `C` (`exists_not_isEdge_of_ncard_eq_four`,
  `eq_of_not_isEdge_of_square`); so `u₁, u₂ ∈ V(C)`, `u₁ ∼ u₂`, and `V(C) = {u₁, u₂, ū₁, ū₂}` with
  the diagonals `{u₁, ū₁}`, `{u₂, ū₂}`.
* Step 5: `Z₀` has exactly one nonedge (`exists_apexPair_of_bipyramid`), so `V(Z₀) ∩ V(C)` is
  `{u₁, ū₂}` or `{u₂, ū₁}`. The renaming `0 ↔ 1`, `2 ↔ 3` is this case split, and
  `exists_labelling_aux` builds the labelling `σ = ![s₀, s₁, s₂, s₃, x, y, w]` in either case.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Helpers -/

/-- A vertex of a face `G` of `X` is a vertex of `X` lying in `G`. -/
private theorem mem_extremePoints_face {G : Face X} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ X := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- The two endpoints of an edge are distinct. -/
private theorem ne_of_isEdge {a b : E} (h : IsEdge X a b) : a ≠ b :=
  (isEdge_iff_isFaceOf_segment.1 h).1

/-- A type with two elements has no three distinct elements. -/
private theorem false_of_natCard_eq_two {α : Type*} (h : Nat.card α = 2) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨u, v, -, huv⟩ := Nat.card_eq_two_iff.1 h
  have hmem : ∀ z : α, z = u ∨ z = v := fun z ↦ by
    have : z ∈ ({u, v} : Set α) := huv ▸ mem_univ z
    exact this
  rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;> rcases hmem c with rfl | rfl <;>
    first | exact hab rfl | exact hac rfl | exact hbc rfl

/-- (F4) for a square: a vertex `s` of a face `C` of rank `3` with four vertices has at most one
non-neighbour in `C`, as it has two neighbours in the polygon `C` (`natCard_polygon_edges_mem`),
which are its neighbours in `X` inside `C` (F1, `isEdge_face_iff`). -/
private theorem eq_of_not_isEdge_of_square (hX : PolytopeSet X) {C : Face X} (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) {s t t' : E}
    (hs : s ∈ extremePoints ℝ (C : Set E)) (ht : t ∈ extremePoints ℝ (C : Set E))
    (ht' : t' ∈ extremePoints ℝ (C : Set E)) (hst : s ≠ t) (hst' : s ≠ t')
    (nst : ¬ IsEdge X s t) (nst' : ¬ IsEdge X s t') : t = t' := by
  have hCp : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have h2 := hCp.natCard_polygon_edges_mem (Face.finrank_vectorSpan_of_rank_eq_add_one C hC) hs
  rw [hCp.natCard_edges_mem_eq_ncard_isEdge hs] at h2
  by_contra htt
  have hsub : {u | IsEdge (C : Set E) s u} ⊆ extremePoints ℝ (C : Set E) \ {s, t, t'} := by
    intro u hu
    have hu' := (isEdge_face_iff C (extremePoints_subset hs)
      (extremePoints_subset hu.mem_extremePoints_right)).1 hu
    refine ⟨hu.mem_extremePoints_right, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨(isEdge_iff_isFaceOf_segment.1 hu).1.symm, ?_, ?_⟩
    · rintro rfl
      exact nst hu'
    · rintro rfl
      exact nst' hu'
  have h3 : ({s, t, t'} : Set E).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hst, hst']), ncard_pair htt]
  have := ncard_le_ncard hsub (hCp.extremePoints_finite.sdiff)
  rw [ncard_sdiff (insert_subset hs (insert_subset ht (singleton_subset_iff.2 ht'))), h3,
    hC4] at this
  omega

/-! ### Step 4: the neighbours of `w` form a clique -/

/-- **Step 4**, the clique (the sparse polar structure lemma (a)(v), with (TZ) only at `w`): let `X`
have dimension `4`, and let `w` be a vertex of degree four every facet through which is a
tetrahedron or has five vertices and nine edges. Then two distinct neighbours `a, b` of `w` are
adjacent. For a third neighbour `c`, the facet `G ∋ w` with `N(w) ∩ V(G) = {a, b, c}`
(`existsUnique_facet_inter_neighbours_eq`) is a tetrahedron (F1), or of kind Z; then its fifth
vertex `z` is a non-neighbour of `w`, and `{w, z}` is its only nonedge
(`exists_apexPair_of_bipyramid`). -/
private theorem isEdge_of_isEdge_of_degree_four_of_mem (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {w : E} (hw : w ∈ extremePoints ℝ X)
    (hdeg : Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 4)
    (hTZ : ∀ G : Face X, G.rank = 4 → w ∈ (G : Set E) →
      (extremePoints ℝ (G : Set E)).ncard = 4 ∨ ((extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    {a b : E} (ha : IsEdge X w a) (hb : IsEdge X w b) (hab : a ≠ b) : IsEdge X a b := by
  classical
  have hN4 : {v | IsEdge X w v}.ncard = 4 := by
    rw [← hX.natCard_edges_mem_eq_ncard_isEdge hw, hdeg]
  have hNfin : {v | IsEdge X w v}.Finite :=
    hX.extremePoints_finite.subset fun _ h ↦ h.mem_extremePoints_right
  obtain ⟨c, hc, hcab⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := {a, b})
    (t := {v | IsEdge X w v}) (by rw [ncard_pair hab, hN4]; norm_num)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hcab
  have hT : ({a, b, c} : Set E) ⊆ {v | IsEdge X w v} :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.2 hc))
  have hT3 : ({a, b, c} : Set E).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hab, Ne.symm hcab.1]), ncard_pair (Ne.symm hcab.2)]
  obtain ⟨G, ⟨hG, hwG, hGT⟩, -⟩ := existsUnique_facet_inter_neighbours_eq hX h4 hw hdeg hT hT3
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hG3 := Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG
  have hwG' : w ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_face.2 ⟨hwG, hw⟩
  have hTG : ({a, b, c} : Set E) ⊆ extremePoints ℝ (G : Set E) := hGT ▸ inter_subset_right
  have haG := hTG (mem_insert _ _)
  have hbG := hTG (mem_insert_of_mem _ (mem_insert _ _))
  have hwT : w ∉ ({a, b, c} : Set E) := fun h ↦ ne_of_isEdge (hT h) rfl
  rcases hTZ G hG hwG with h4' | ⟨h5, h9⟩
  · exact (isEdge_face_iff G (extremePoints_subset haG) (extremePoints_subset hbG)).1
      (hGp.isEdge_of_ncard_extremePoints_eq (by rw [h4', hG3]) haG hbG hab)
  obtain ⟨z, hz, hzT⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := insert w {a, b, c})
    (t := extremePoints ℝ (G : Set E)) (by rw [ncard_insert_of_notMem hwT, hT3, h5]; norm_num)
  have hzw : z ≠ w := fun h ↦ hzT (h ▸ mem_insert _ _)
  have nwz : ¬ IsEdge X w z := fun h ↦ hzT (mem_insert_of_mem _ (hGT ▸ ⟨h, hz⟩))
  obtain ⟨p, -, q, -, -, -, huniq⟩ := exists_apexPair_of_bipyramid hX h5 h9
  have haw : a ≠ w := (ne_of_isEdge ha).symm
  have hbw : b ≠ w := (ne_of_isEdge hb).symm
  by_contra nab
  rcases huniq a haG b hbG hab nab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases huniq w hwG' z hz (Ne.symm hzw) nwz with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    first | exact haw h1.symm | exact hbw h1.symm

/-! ### Step 5: the labelling -/

/-- **Step 5**, the labelling: given names `s₀, s₁, s₂, s₃` of the vertices of the square `C` with
`[s₀, s₂]`, `[s₁, s₃]`, `[w, s₀]`, `[w, s₁]` not edges, every other nonedge inside `V(C)`, and a
facet `G` with vertices `x, y, w, s₀, s₃`, the map `σ = ![s₀, s₁, s₂, s₃, x, y, w]` is the labelling
of the paired square structure lemma (a). It is injective as its range is `V(X)`, of size `7`; the
nonedges inside `V(C)` are the two diagonals, as each vertex of `C` has one non-neighbour in `C`
(`eq_of_not_isEdge_of_square`). -/
private theorem exists_labelling_aux (hX : PolytopeSet X) (h7 : (extremePoints ℝ X).ncard = 7)
    {C Q₁ Q₂ G : Face X} (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hG : G.rank = 4) {s₀ s₁ s₂ s₃ x y w : E}
    (hV : extremePoints ℝ (C : Set E) = {s₀, s₁, s₂, s₃})
    (hVX : extremePoints ℝ X = insert x (insert y (insert w (extremePoints ℝ (C : Set E)))))
    (hQx : extremePoints ℝ (Q₁ : Set E) = insert x (extremePoints ℝ (C : Set E)))
    (hQy : extremePoints ℝ (Q₂ : Set E) = insert y (extremePoints ℝ (C : Set E)))
    (hGV : extremePoints ℝ (G : Set E) = {x, y, w, s₀, s₃})
    (n02 : ¬ IsEdge X s₀ s₂) (n13 : ¬ IsEdge X s₁ s₃) (nw0 : ¬ IsEdge X w s₀)
    (nw1 : ¬ IsEdge X w s₁)
    (hnon : ∀ a ∈ extremePoints ℝ X, ∀ b ∈ extremePoints ℝ X, a ≠ b → ¬ IsEdge X a b →
      (a ∈ extremePoints ℝ (C : Set E) ∧ b ∈ extremePoints ℝ (C : Set E)) ∨
        (a = w ∧ (b = s₀ ∨ b = s₁)) ∨ (b = w ∧ (a = s₀ ∨ a = s₁))) :
    ∃ σ : Fin 7 → E, Function.Injective σ ∧ Set.range σ = extremePoints ℝ X ∧
      extremePoints ℝ (Q₁ : Set E) = σ '' ↑({0, 1, 2, 3, 4} : Finset (Fin 7)) ∧
      extremePoints ℝ (Q₂ : Set E) = σ '' ↑({0, 1, 2, 3, 5} : Finset (Fin 7)) ∧
      (∀ i j : Fin 7, i ≠ j → (¬ IsEdge X (σ i) (σ j) ↔
        ({i, j} : Finset (Fin 7)) ∈ ({{0, 2}, {1, 3}, {0, 6}, {1, 6}} : Finset (Finset (Fin 7))))) ∧
      ∃ G : Face X, G.rank = 4 ∧
        extremePoints ℝ (G : Set E) = σ '' ↑({0, 3, 4, 5, 6} : Finset (Fin 7)) := by
  classical
  let σ : Fin 7 → E := ![s₀, s₁, s₂, s₃, x, y, w]
  have hrange : Set.range σ = extremePoints ℝ X := by
    rw [hVX, hV]
    ext v
    simp only [σ, Matrix.range_cons, Matrix.range_empty, union_empty, mem_union,
      mem_singleton_iff, mem_insert_iff]
    tauto
  have hinj : Function.Injective σ := by
    refine injOn_univ.1 (injOn_of_ncard_image_eq ?_)
    rw [image_univ, hrange, h7, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hVσ : extremePoints ℝ (C : Set E) = σ '' ↑({0, 1, 2, 3} : Finset (Fin 7)) := by
    rw [hV]
    ext v
    simp [σ, image_insert_eq]
  refine ⟨σ, hinj, hrange, ?_, ?_, ?_, G, hG, ?_⟩
  · rw [hQx, hV]
    ext v
    simp [σ, image_insert_eq]
    tauto
  · rw [hQy, hV]
    ext v
    simp [σ, image_insert_eq]
    tauto
  · intro i j hij
    have hL : ∀ i j : Fin 7, ({i, j} : Finset (Fin 7)) ∈
        ({{0, 2}, {1, 3}, {0, 6}, {1, 6}} : Finset (Finset (Fin 7))) ↔
        (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
          (i = 0 ∧ j = 6) ∨ (i = 6 ∧ j = 0) ∨ (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) := by
      decide
    rw [hL]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hσC : ∀ k, σ k ∈ extremePoints ℝ (C : Set E) ↔ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
        fun k ↦ by rw [hVσ, hinj.mem_set_image]; simp
      rcases hnon _ (hrange ▸ mem_range_self i) _ (hrange ▸ mem_range_self j) (hinj.ne hij) h with
        ⟨hi, hj⟩ | ⟨hi, hj | hj⟩ | ⟨hj, hi | hi⟩
      · -- inside `V(C)`, the only non-neighbour of `σ i` is the opposite vertex
        have key : ∀ k, (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) → i ≠ k → ¬ IsEdge X (σ i) (σ k) →
            j = k := fun k hk hik nk ↦ hinj (eq_of_not_isEdge_of_square hX hC hC4 hi hj
              ((hσC k).2 hk) (hinj.ne hij) (hinj.ne hik) h nk)
        rcases (hσC i).1 hi with rfl | rfl | rfl | rfl
        · rw [key 2 (by decide) (by decide) n02]; decide
        · rw [key 3 (by decide) (by decide) n13]; decide
        · rw [key 0 (by decide) (by decide) fun e ↦ n02 e.symm]; decide
        · rw [key 1 (by decide) (by decide) fun e ↦ n13 e.symm]; decide
      · rw [show i = 6 from hinj hi, show j = 0 from hinj hj]; decide
      · rw [show i = 6 from hinj hi, show j = 1 from hinj hj]; decide
      · rw [show j = 6 from hinj hj, show i = 0 from hinj hi]; decide
      · rw [show j = 6 from hinj hj, show i = 1 from hinj hi]; decide
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [n02, fun e ↦ n02 e.symm, n13, fun e ↦ n13 e.symm, fun e ↦ nw0 e.symm, nw0,
        fun e ↦ nw1 e.symm, nw1]
  · rw [hGV]
    ext v
    simp [σ, image_insert_eq]
    tauto

/-! ### The labelling -/

/-- A facet of a `4`-polytope with five vertices and five facets has eight edges. -/
private theorem natCard_edges_eq_eight_of_five_facets (hX : PolytopeSet X) {Q : Face X}
    (hQ : Q.rank = 4) (h5 : (extremePoints ℝ (Q : Set E)).ncard = 5)
    (hf : Nat.card {K : Face (Q : Set E) // K.rank = 3} = 5) :
    Nat.card {K : Face (Q : Set E) // K.rank = 2} = 8 := by
  have hQp : PolytopeSet (Q : Set E) := Q.isFaceOf.polytopeSet hX
  rcases (five_vertex_counts hQp (Face.finrank_vectorSpan_of_rank_eq_add_one Q (k := 3) hQ)
    h5).1 with ⟨h8, -⟩ | ⟨-, h6⟩
  · exact h8
  · omega

/-- Let `V` have four elements, each with exactly one non-neighbour in `V`, and suppose that the
non-neighbour of an element outside `{u₁, u₂}` lies in `{u₁, u₂}`. Then `u₁` and `u₂` are
adjacent: otherwise an element `t ∉ {u₁, u₂}` of `V` has no non-neighbour in `V`. -/
private theorem isEdge_of_unique_nonneighbour {V : Set E} (hV : V.ncard = 4) {u₁ u₂ : E}
    (hu₁V : u₁ ∈ V) (hu₂V : u₂ ∈ V) (hu₁₂ : u₁ ≠ u₂)
    (huq : ∀ {s t t' : E}, s ∈ V → t ∈ V → t' ∈ V → s ≠ t → s ≠ t' → ¬ IsEdge X s t →
      ¬ IsEdge X s t' → t = t')
    (hbar : ∀ s ∈ V, ∃ s' ∈ V, s' ≠ s ∧ ¬ IsEdge X s s')
    (hK : ∀ s ∈ V, ∀ t ∈ V, s ≠ t → ¬ IsEdge X s t → s ∉ ({u₁, u₂} : Set E) →
      t ∈ ({u₁, u₂} : Set E)) : IsEdge X u₁ u₂ := by
  by_contra n12
  obtain ⟨t, ht, htU⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := {u₁, u₂}) (t := V)
    (by rw [ncard_pair hu₁₂, hV]; norm_num)
  obtain ⟨t', ht', ht't, ntt'⟩ := hbar t ht
  have h := hK t ht t' ht' (Ne.symm ht't) ntt' htU
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h htU
  rcases h with h | h
  · rw [h] at ntt'
    exact htU.2 (huq hu₁V hu₂V ht hu₁₂ (Ne.symm htU.1) n12 fun e ↦ ntt' e.symm).symm
  · rw [h] at ntt'
    exact htU.1 (huq hu₂V hu₁V ht (Ne.symm hu₁₂) (Ne.symm htU.2) (fun e ↦ n12 e.symm)
      fun e ↦ ntt' e.symm).symm

/-- **Part (a), Steps 4-5**: let `X` be a polytope of dimension `4`
with seven vertices and seventeen edges, `Q₁ ≠ Q₂` facets with five vertices and five facets each,
`C` a square (rank `3`, four vertices) with `C ≤ Q₁`, `C ≤ Q₂`, and let `X` have two facets of kind
S (five vertices, eight edges), one of kind Z (five vertices, nine edges) and five tetrahedra. Then
there is a bijection `σ` from `Fin 7` onto the vertices of `X` with `V(Q₁) = σ{0, 1, 2, 3, 4}` and
`V(Q₂) = σ{0, 1, 2, 3, 5}`, whose nonedges are exactly `{0, 2}`, `{1, 3}`, `{0, 6}`, `{1, 6}`, and
such that `σ{0, 3, 4, 5, 6}` is the vertex set of a facet (the facet of kind Z). -/
theorem exists_pairedSquare_labelling_of_seventeen (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h17 : Nat.card {K : Face X // K.rank = 2} = 17) {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4)
    (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂) (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧ Nat.card
    {K : Face (Q₁ : Set E) // K.rank = 3} = 5) (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
    Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5) (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁) (hC₂ : C ≤ Q₂) (hS : Nat.card
    {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card
    {K : Face (G : Set E) // K.rank = 2} = 8} = 2) (hZ : Nat.card {G : Face X // G.rank = 4 ∧
    (extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} =
    1) (hT : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4} = 5) :
    ∃ σ : Fin 7 → E, Function.Injective σ ∧ Set.range σ = extremePoints ℝ X ∧ extremePoints ℝ
    (Q₁ : Set E) = σ '' ↑({0, 1, 2, 3, 4} : Finset (Fin 7)) ∧ extremePoints ℝ (Q₂ : Set E) = σ ''
    ↑({0, 1, 2, 3, 5} : Finset (Fin 7)) ∧ (∀ i j : Fin 7, i ≠ j → (¬ IsEdge X (σ i) (σ j) ↔
    ({i, j} : Finset (Fin 7)) ∈ ({{0, 2}, {1, 3}, {0, 6}, {1, 6}} : Finset (Finset (Fin 7))))) ∧ ∃
    G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = σ ''
    ↑({0, 3, 4, 5, 6} : Finset (Fin 7)) := by
  classical
  obtain ⟨x, y, w, u₁, u₂, ⟨hxC, hyC, hwC, hxy, hxw, hyw⟩, hVX, ⟨hQx, hQy⟩,
      ⟨hu₁X, hu₂X, hu₁₂, hu₁w, hu₂w, nwu₁, nwu₂⟩, hnon, Z₀, hZ₀, hZ5, hZ9, hxZ, hyZ, hwZ, hZC⟩ :=
    exists_nonEdges_of_shared_base_of_seventeen hX h4 h7 h17 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4 hC₁ hC₂ hS
      hZ hT
  set V := extremePoints ℝ (C : Set E) with hVdef
  have hVfin : V.Finite := (C.isFaceOf.polytopeSet hX).extremePoints_finite
  have hVsub : V ⊆ extremePoints ℝ X := fun v hv ↦ (mem_extremePoints_face.1 hv).2
  have hxX : x ∈ extremePoints ℝ X := hVX ▸ mem_insert _ _
  have hyX : y ∈ extremePoints ℝ X := hVX ▸ mem_insert_of_mem _ (mem_insert _ _)
  have hwX : w ∈ extremePoints ℝ X :=
    hVX ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))
  have hwV : w ∉ V := fun h ↦ hwC (extremePoints_subset h)
  -- Step 4: the neighbours of `w` are the vertices other than `w, u₁, u₂`, so `deg w = 4`
  have hNw : ∀ v, IsEdge X w v ↔ v ∈ extremePoints ℝ X ∧ v ≠ w ∧ v ≠ u₁ ∧ v ≠ u₂ := by
    intro v
    refine ⟨fun h ↦ ⟨h.mem_extremePoints_right, (ne_of_isEdge h).symm, ?_, ?_⟩,
      fun ⟨hv, hvw, hv₁, hv₂⟩ ↦ ?_⟩
    · rintro rfl
      exact nwu₁ h
    · rintro rfl
      exact nwu₂ h
    by_contra h
    rcases hnon w hwX v hv (Ne.symm hvw) h with ⟨h', -⟩ | ⟨-, h' | h'⟩ | ⟨h', -⟩
    exacts [hwV h', hv₁ h', hv₂ h', hvw h']
  have hdeg : Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 4 := by
    have hN : {v | IsEdge X w v} = extremePoints ℝ X \ {w, u₁, u₂} := by
      ext v
      simp only [mem_ofPred_eq, hNw, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
    rw [hX.natCard_edges_mem_eq_ncard_isEdge hwX, hN, ncard_sdiff (insert_subset hwX
      (insert_subset hu₁X (singleton_subset_iff.2 hu₂X))), h7,
      ncard_insert_of_notMem (by simp [hu₁w.symm, hu₂w.symm]), ncard_pair hu₁₂]
  -- the facets through `w` are tetrahedra or of kind Z: those of kind S are `Q₁`, `Q₂`
  have hcap := ncard_extremePoints_facet_le_five_of_shared_base hX h4 (by omega) hQ₁ hQ₂ hne hS₁
    hS₂ hC hC4 hC₁ hC₂ (by omega)
  have hQ8 := fun Q : Face X ↦ natCard_edges_eq_eight_of_five_facets hX (Q := Q)
  have hwQ : ∀ Q : Face X, ∀ v, extremePoints ℝ (Q : Set E) = insert v V → v ≠ w →
      w ∉ (Q : Set E) := fun Q v hQv hvw hwQ ↦ by
    have h : w ∈ extremePoints ℝ (Q : Set E) := mem_extremePoints_face.2 ⟨hwQ, hwX⟩
    rw [hQv] at h
    exact h.elim (fun h ↦ hvw h.symm) hwV
  have hTZ : ∀ G : Face X, G.rank = 4 → w ∈ (G : Set E) →
      (extremePoints ℝ (G : Set E)).ncard = 4 ∨ ((extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9) := by
    intro G hG hwG
    have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
    have hG3 := Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG
    have h4le := hGp.finrank_vectorSpan_add_one_le_ncard ⟨w, hwG⟩
    rw [hG3] at h4le
    rcases (by have := hcap G hG; omega : (extremePoints ℝ (G : Set E)).ncard = 4 ∨
        (extremePoints ℝ (G : Set E)).ncard = 5) with h4' | h5
    · exact Or.inl h4'
    rcases (five_vertex_counts hGp hG3 h5).1 with ⟨h8, -⟩ | ⟨h9, -⟩
    · exfalso
      refine false_of_natCard_eq_two hS (a := ⟨Q₁, hQ₁, hS₁.1, hQ8 Q₁ hQ₁ hS₁.1 hS₁.2⟩)
        (b := ⟨Q₂, hQ₂, hS₂.1, hQ8 Q₂ hQ₂ hS₂.1 hS₂.2⟩) (c := ⟨G, hG, h5, h8⟩)
        (fun h ↦ hne (congrArg Subtype.val h)) (fun h ↦ ?_) (fun h ↦ ?_)
      · exact hwQ Q₁ x hQx hxw (by rw [Subtype.mk.inj h]; exact hwG)
      · exact hwQ Q₂ y hQy hyw (by rw [Subtype.mk.inj h]; exact hwG)
    · exact Or.inr ⟨h5, h9⟩
  have hcl : ∀ a b, IsEdge X w a → IsEdge X w b → a ≠ b → IsEdge X a b := fun a b ha hb hab ↦
    isEdge_of_isEdge_of_degree_four_of_mem hX h4 hwX hdeg hTZ ha hb hab
  -- each vertex of the square has exactly one non-neighbour in the square
  have huq : ∀ {s t t' : E}, s ∈ V → t ∈ V → t' ∈ V → s ≠ t → s ≠ t' → ¬ IsEdge X s t →
      ¬ IsEdge X s t' → t = t' := fun hs ht ht' hst hst' n n' ↦
    eq_of_not_isEdge_of_square hX hC hC4 hs ht ht' hst hst' n n'
  have hbar : ∀ s ∈ V, ∃ s' ∈ V, s' ≠ s ∧ ¬ IsEdge X s s' := fun s hs ↦
    exists_not_isEdge_of_ncard_eq_four hX hC hC4 hs
  -- the non-neighbour in `V(C)` of a neighbour `s ∈ V(C)` of `w` is `u₁` or `u₂` (clique)
  have hK : ∀ s ∈ V, ∀ t ∈ V, s ≠ t → ¬ IsEdge X s t → s ∉ ({u₁, u₂} : Set E) →
      t ∈ ({u₁, u₂} : Set E) := by
    intro s hs t ht hst nst hsU
    by_contra htU
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hsU htU
    exact nst (hcl s t ((hNw s).2 ⟨hVsub hs, fun e ↦ hwV (e ▸ hs), hsU.1, hsU.2⟩)
      ((hNw t).2 ⟨hVsub ht, fun e ↦ hwV (e ▸ ht), htU.1, htU.2⟩) hst)
  -- `u₁, u₂ ∈ V(C)`: otherwise the other one is the non-neighbour of three vertices of `C`
  have hmem : ∀ u u', ({u₁, u₂} : Set E) = {u, u'} → u ∈ V := by
    intro u u' hU
    by_contra hu
    rw [hU] at hK
    have hK' : ∀ s ∈ V, s ≠ u' → u' ∈ V ∧ ¬ IsEdge X u' s := by
      intro s hs hsu'
      obtain ⟨t, ht, hts, nst⟩ := hbar s hs
      have htU := hK s hs t ht (Ne.symm hts) nst (by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨fun e ↦ hu (e ▸ hs), hsu'⟩)
      rcases htU with h | h
      · exact absurd (h ▸ ht) hu
      · exact ⟨h ▸ ht, fun e ↦ nst (h ▸ e.symm)⟩
    obtain ⟨t, ht, htu'⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := {u'}) (t := V)
      (by rw [ncard_singleton, hC4]; norm_num)
    obtain ⟨t', ht', ht't⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := {u', t}) (t := V)
      (by have := ncard_insert_le u' {t}; rw [ncard_singleton] at this; omega)
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at htu' ht't
    obtain ⟨hu'V, n⟩ := hK' t ht htu'
    obtain ⟨-, n'⟩ := hK' t' ht' ht't.1
    exact ht't.2 (huq hu'V ht ht' (Ne.symm htu') (Ne.symm ht't.1) n n').symm
  have hu₁V : u₁ ∈ V := hmem u₁ u₂ rfl
  have hu₂V : u₂ ∈ V := hmem u₂ u₁ (pair_comm _ _)
  -- `u₁ ∼ u₂`: otherwise a vertex `t ∉ {u₁, u₂}` of `C` has no non-neighbour in `C`
  have e12 : IsEdge X u₁ u₂ := isEdge_of_unique_nonneighbour hC4 hu₁V hu₂V hu₁₂ huq hbar hK
  -- the diagonals `{u₁, a}` and `{u₂, b}`
  obtain ⟨a, haV, hau₁, n1a⟩ := hbar u₁ hu₁V
  obtain ⟨b, hbV, hbu₂, n2b⟩ := hbar u₂ hu₂V
  have hau₂ : a ≠ u₂ := fun e ↦ n1a (e ▸ e12)
  have hbu₁ : b ≠ u₁ := fun e ↦ n2b (e ▸ e12.symm)
  have hab : a ≠ b := fun e ↦ hu₁₂ (huq haV hu₁V hu₂V hau₁ hau₂
    (fun h ↦ n1a h.symm) fun h ↦ n2b (e ▸ h.symm))
  have eab : IsEdge X a b := by
    by_contra n
    exact hbu₁ (huq haV hu₁V hbV hau₁ hab (fun h ↦ n1a h.symm) n).symm
  have hV4 : V = {u₁, u₂, a, b} := by
    symm
    refine eq_of_subset_of_ncard_le (insert_subset hu₁V (insert_subset hu₂V
      (insert_subset haV (singleton_subset_iff.2 hbV)))) ?_ hVfin
    rw [hC4, ncard_insert_of_notMem (by simp [hu₁₂, hau₁.symm, hbu₁.symm]),
      ncard_insert_of_notMem (by simp [hau₂.symm, hbu₂.symm]), ncard_pair hab]
  -- Step 5: the facet `Z₀` of kind Z has one nonedge, so `V(Z₀) ∩ V(C)` is `{u₁, b}` or `{u₂, a}`
  set VZ := extremePoints ℝ (Z₀ : Set E) with hVZ
  have hZsub : VZ ⊆ extremePoints ℝ X := fun v hv ↦ (mem_extremePoints_face.1 hv).2
  have hwZ' : w ∈ VZ := mem_extremePoints_face.2 ⟨hwZ, hwX⟩
  have hZV : VZ = insert x (insert y (insert w (VZ ∩ V))) := by
    refine Subset.antisymm (fun v hv ↦ ?_) (insert_subset (mem_extremePoints_face.2 ⟨hxZ, hxX⟩)
      (insert_subset (mem_extremePoints_face.2 ⟨hyZ, hyX⟩) (insert_subset hwZ' inter_subset_left)))
    exact (hVX ▸ hZsub hv : v ∈ insert x (insert y (insert w V))).imp_right
      (Or.imp_right (Or.imp_right fun h ↦ ⟨hv, h⟩))
  obtain ⟨p, hp, q, hq, hpq, npq, huZ⟩ := exists_apexPair_of_bipyramid hX hZ5 hZ9
  have hpair : ∀ a₁ ∈ VZ, ∀ b₁ ∈ VZ, ∀ a₂ ∈ VZ, ∀ b₂ ∈ VZ, a₁ ≠ b₁ → a₂ ≠ b₂ →
      ¬ IsEdge X a₁ b₁ → ¬ IsEdge X a₂ b₂ → (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h₁ h₂ n₁ n₂
    rcases huZ a₁ ha₁ b₁ hb₁ h₁ n₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases huZ a₂ ha₂ b₂ hb₂ h₂ n₂ with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      first | exact Or.inl ⟨h.symm, h'.symm⟩ | exact Or.inr ⟨h'.symm, h.symm⟩
  -- `V(Z₀)` contains not both of `u₁, u₂`, not both of `u₁, a`, not both of `u₂, b`
  have F1 : u₁ ∈ VZ → u₂ ∉ VZ := fun h1 h2 ↦ (hpair w hwZ' u₁ h1 w hwZ' u₂ h2 (Ne.symm hu₁w)
    (Ne.symm hu₂w) nwu₁ nwu₂).elim (fun h ↦ hu₁₂ h.2) fun h ↦ hu₂w h.1.symm
  have F2 : u₁ ∈ VZ → a ∉ VZ := fun h1 h2 ↦ (hpair w hwZ' u₁ h1 u₁ h1 a h2 (Ne.symm hu₁w)
    (Ne.symm hau₁) nwu₁ n1a).elim (fun h ↦ hu₁w h.1.symm) fun h ↦ hwV (h.1 ▸ haV)
  have F3 : u₂ ∈ VZ → b ∉ VZ := fun h1 h2 ↦ (hpair w hwZ' u₂ h1 u₂ h1 b h2 (Ne.symm hu₂w)
    (Ne.symm hbu₂) nwu₂ n2b).elim (fun h ↦ hu₂w h.1.symm) fun h ↦ hwV (h.1 ▸ hbV)
  -- `V(Z₀)` contains `u₁` or `u₂`: otherwise its nonedge `{p, q}` would be `{a, b}`
  have F4 : u₁ ∈ VZ ∨ u₂ ∈ VZ := by
    by_contra! h
    have hab' : ∀ v ∈ VZ, v ∈ V → v = a ∨ v = b := fun v hvZ hvV ↦ by
      rw [hV4] at hvV
      rcases hvV with rfl | rfl | h' | h'
      exacts [absurd hvZ h.1, absurd hvZ h.2, Or.inl h', Or.inr h']
    rcases hnon p (hZsub hp) q (hZsub hq) hpq npq with ⟨hpV, hqV⟩ | ⟨-, hq' | hq'⟩ |
        ⟨-, hp' | hp'⟩
    · rcases hab' p hp hpV with rfl | rfl <;> rcases hab' q hq hqV with rfl | rfl
      exacts [hpq rfl, npq eab, npq eab.symm, hpq rfl]
    exacts [h.1 (hq' ▸ hq), h.2 (hq' ▸ hq), h.1 (hp' ▸ hp), h.2 (hp' ▸ hp)]
  -- the second vertex of `V(Z₀) ∩ V(C)`
  have hsecond : ∀ u, ∃ r ∈ VZ, r ∈ V ∧ r ≠ u := fun u ↦ by
    obtain ⟨r, ⟨hrZ, hrV⟩, hru⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := {u})
      (t := VZ ∩ V) (by rw [ncard_singleton, hZC]; norm_num)
    exact ⟨r, hrZ, hrV, hru⟩
  have hPeq : ∀ u v, u ∈ VZ → u ∈ V → v ∈ VZ → v ∈ V → u ≠ v → VZ ∩ V = {u, v} :=
    fun u v huZ huV hvZ hvV huv ↦ (eq_of_subset_of_ncard_le
      (insert_subset (mem_inter huZ huV) (singleton_subset_iff.2 (mem_inter hvZ hvV)))
      (by rw [hZC, ncard_pair huv]) (hVfin.subset inter_subset_right)).symm
  rcases F4 with h1 | h2
  · -- `V(Z₀) ∩ V(C) = {u₁, b}`: the labelling `u₁, u₂, a, b, x, y, w`
    obtain ⟨r, hrZ, hrV, hru⟩ := hsecond u₁
    rw [hV4] at hrV
    rcases hrV with h | h | h | h
    · exact absurd h hru
    · exact absurd (h ▸ hrZ) (F1 h1)
    · exact absurd (h ▸ hrZ) (F2 h1)
    rw [h] at hrZ
    have hP := hPeq u₁ b h1 hu₁V hrZ hbV hbu₁.symm
    exact exists_labelling_aux hX h7 hC hC4 hZ₀ hV4 hVX hQx hQy (by rw [← hVZ, hZV, hP]) n1a n2b
      nwu₁ nwu₂ hnon
  · -- `V(Z₀) ∩ V(C) = {u₂, a}`: the labelling `u₂, u₁, b, a, x, y, w`
    obtain ⟨r, hrZ, hrV, hru⟩ := hsecond u₂
    rw [hV4] at hrV
    rcases hrV with h | h | h | h
    · exact absurd (h ▸ hrZ) fun h1 ↦ F1 h1 h2
    · exact absurd h hru
    · rw [h] at hrZ
      have hP := hPeq u₂ a h2 hu₂V hrZ haV hau₂.symm
      refine exists_labelling_aux hX h7 hC hC4 hZ₀
        (by rw [← hVdef, hV4, insert_comm u₁ u₂, pair_comm a b]) hVX hQx hQy
        (by rw [← hVZ, hZV, hP]) n2b n1a nwu₂ nwu₁ fun c hc d hd hcd ncd ↦ ?_
      rcases hnon c hc d hd hcd ncd with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, h'.symm⟩)
      · exact Or.inr (Or.inr ⟨h, h'.symm⟩)
    · exact absurd (h ▸ hrZ) (F3 h2)

end PolytopeSet

end KalaiD5
