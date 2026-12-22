/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SharedSquareEdgeFloors
public import LeanPool.KalaiD5.LocalGeometry.SparsePolarFacets

/-!
# Two square pyramids on a common square base with seventeen edges: the nonedges

Setting (PQ): `X` is a polytope of dimension `4` with seven vertices and seventeen edges (faces of
rank `2`); `Q₁ ≠ Q₂` are facets with five vertices and five facets each; `C` is a square (rank `3`,
four vertices) with `C ≤ Q₁`, `C ≤ Q₂`; and `X` has two facets of kind S (five vertices, eight
edges), one of kind Z (five vertices, nine edges) and five tetrahedra. Write `V(F)` for
`extremePoints ℝ (F : Set E)`. The public result is
`PolytopeSet.exists_nonEdges_of_shared_base_of_seventeen`.

* Step 0 (`exists_extremePoints_eq_insert`, `isEdge_of_extremePoints_eq_insert`,
  `eq_or_eq_of_ridge_le`): `V(Q₁) = V(C) ⊔ {x}`, `V(Q₂) = V(C) ⊔ {y}` with `x ≠ y`
  (`PolytopeSet.eq_of_extremePoints_eq`), `V(X) = V(C) ⊔ {x, y, w}`, the apices `x`, `y` are
  adjacent to every vertex of `C`, and `C` lies in no facet other than `Q₁`, `Q₂`.
* Step 1 (`ncard_extremePoints_facet_le_five_of_shared_base`, `five_vertex_counts`,
  `ncard_extremePoints_inter_le_two_of_not_le`, `subset_of_subset_union`): every facet has at most
  five vertices (`f₀ ≤ 8`, `f₁ ≤ 19`); `Q₁` and `Q₂` have eight edges, so a facet `R` of kind Z is
  neither of them, `|V(R) ∩ V(C)| ≤ 2` (2a), and so `x, y, w ∈ R` and `|V(R) ∩ V(C)| = 2` (2c).
* Step 3 (`isEdge_of_tetrahedron`, `natCard_edges_mem_eq_four`, `false_of_not_isEdge`): if `[x, y]`
  were not an edge, every tetrahedron, whose vertices are pairwise adjacent and of which at most two
  lie in `C`, would contain `w`; in a facet of kind Z the pair `{x, y}` would be the apex pair
  (`exists_apexPair_of_bipyramid`) and `w` would lie in four of its edges. Then `T(w) = 5` and
  `Z^(w) = 0`, against the parity of `T(w) + Z^(w)` (`even_natCard_tetrahedra_add_apices`).
* Step 2 (`ncard_nonEdges_add`, `nonEdges_face`, `eq_or_eq_of_not_isEdge`): there are
  `7 · 6 - 2 · 17 = 8` ordered nonedges, four inside `V(C)` (its diagonals,
  `natCard_polygon_edges`);
  as `x ∼ y`, each of the other four contains `w`, so `w` has exactly two non-neighbours `u₁ ≠ u₂`.

The order is Step 3 before the count of Step 2, which uses `x ∼ y`. The hypothesis `hS`
(`#S = 2`) is not needed for Steps 0-3; it is kept, as in (PQ), and named `_hS`.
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

/-- The vertices of a face of `X` are vertices of `X`. -/
private theorem extremePoints_face_subset (G : Face X) :
    extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X := fun _ h ↦ (mem_extremePoints_face.1 h).2

/-- **Step 1** (2c), on finite sets: if a finite set `A` lies in `S ∪ B`, meets `B` in at most two
points and has at least `|S| + 2` elements, then `S ⊆ A` and `A` meets `B` in exactly two points. -/
private theorem subset_of_subset_union {α : Type*} {A S B : Set α} (hA : A ⊆ S ∪ B)
    (hS : S.Finite) (hAfin : A.Finite) (hB : (A ∩ B).ncard ≤ 2) (hn : S.ncard + 2 ≤ A.ncard) :
    S ⊆ A ∧ (A ∩ B).ncard = 2 := by
  have hsub : A ⊆ (S ∩ A) ∪ (A ∩ B) := fun z hz ↦
    (hA hz).imp (fun h ↦ ⟨h, hz⟩) fun h ↦ ⟨hz, h⟩
  have h1 := (ncard_le_ncard hsub ((hS.subset inter_subset_left).union
    (hAfin.subset inter_subset_left))).trans (ncard_union_le _ _)
  have hc := ncard_le_ncard (inter_subset_left (s := S) (t := A)) hS
  have heq := eq_of_subset_of_ncard_le (inter_subset_left (s := S) (t := A)) (by omega) hS
  refine ⟨fun z hz ↦ ?_, by omega⟩
  have : z ∈ S ∩ A := by rw [heq]; exact hz
  exact this.2

/-- (F1) for tetrahedra: two distinct vertices of a face `G` of rank `4` with four vertices span an
edge of `X` (`isEdge_of_ncard_extremePoints_eq`, `isEdge_face_iff`). -/
private theorem isEdge_of_tetrahedron (hX : PolytopeSet X) {G : Face X} (hG : G.rank = 4)
    (h4 : (extremePoints ℝ (G : Set E)).ncard = 4) {p q : E}
    (hp : p ∈ extremePoints ℝ (G : Set E)) (hq : q ∈ extremePoints ℝ (G : Set E)) (hpq : p ≠ q) :
    IsEdge X p q := by
  have h3 := Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  exact (isEdge_face_iff G (extremePoints_subset hp) (extremePoints_subset hq)).1
    (hGp.isEdge_of_ncard_extremePoints_eq (by rw [h4, h3]) hp hq hpq)

/-- In a face `G` of `X` with five vertices and nine edges, if `{x, y}` is a nonedge of `X` between
vertices of `G`, every other vertex `w` of `G` lies in four edges of `G`: `{x, y}` is the apex pair,
the only nonedge between vertices of `G` (`exists_apexPair_of_bipyramid`), so `w` is adjacent to the
four other vertices (`natCard_edges_mem_eq_ncard_isEdge`, `isEdge_face_iff`). -/
private theorem natCard_edges_mem_eq_four (hX : PolytopeSet X) {G : Face X}
    (h5 : (extremePoints ℝ (G : Set E)).ncard = 5)
    (h9 : Nat.card {K : Face (G : Set E) // K.rank = 2} = 9) {x y w : E}
    (hx : x ∈ extremePoints ℝ (G : Set E)) (hy : y ∈ extremePoints ℝ (G : Set E)) (hxy : x ≠ y)
    (nxy : ¬ IsEdge X x y) (hw : w ∈ extremePoints ℝ (G : Set E)) (hwx : w ≠ x) (hwy : w ≠ y) :
    Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 4 := by
  obtain ⟨p, -, q, -, -, -, huniq⟩ := exists_apexPair_of_bipyramid hX h5 h9
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hset : {u | IsEdge (G : Set E) w u} = extremePoints ℝ (G : Set E) \ {w} := by
    ext u
    simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
    refine ⟨fun h ↦ ⟨h.mem_extremePoints_right, (isEdge_iff_isFaceOf_segment.1 h).1.symm⟩,
      fun ⟨hu, huw⟩ ↦ ?_⟩
    by_contra h
    have nwu : ¬ IsEdge X w u := fun h' ↦
      h ((isEdge_face_iff G (extremePoints_subset hw) (extremePoints_subset hu)).2 h')
    rcases huniq x hx y hy hxy nxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases huniq w hw u hu (Ne.symm huw) nwu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      first | exact hwx rfl | exact hwy rfl
  rw [hGp.natCard_edges_mem_eq_ncard_isEdge hw, hset, ncard_sdiff_singleton_of_mem hw, h5]

/-! ### Step 3: the apices are adjacent -/

/-- **Step 3** (triangular-face parity): under (cap), let `x, y, w` be
distinct vertices with `[x, y]` not an edge, such that every tetrahedral facet contains `w` and
every facet of kind Z contains `x, y, w`. Then `T(w) = #T` and `Z^(w) = 0`, as `w` lies in four
edges of each facet of kind Z (`natCard_edges_mem_eq_four`); so `#T` is even
(`even_natCard_tetrahedra_add_apices`), and `#T = 5` is impossible. -/
private theorem false_of_not_isEdge (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5)
    (hT : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4} = 5)
    {x y w : E} (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) (nxy : ¬ IsEdge X x y)
    (hwX : w ∈ extremePoints ℝ X)
    (htet : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 →
      w ∈ (G : Set E))
    (hmem : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 5 →
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 →
      x ∈ extremePoints ℝ (G : Set E) ∧ y ∈ extremePoints ℝ (G : Set E) ∧
        w ∈ extremePoints ℝ (G : Set E)) : False := by
  have hpar := even_natCard_tetrahedra_add_apices hX h4 hcap hwX
  have hTw : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4 ∧
      w ∈ (G : Set E)} = 5 := by
    rw [← hT]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun G ↦
      ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, htet G h.1 h.2⟩⟩)
  have hZw : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} = 0 := by
    refine Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨G, hG, h5, h9, _, h3⟩ ↦ ?_⟩)
    obtain ⟨hx, hy, hw⟩ := hmem G hG h5 h9
    have := natCard_edges_mem_eq_four hX h5 h9 hx hy hxy nxy hw hwx hwy
    omega
  rw [hTw, hZw] at hpar
  obtain ⟨r, hr⟩ := hpar
  omega

/-! ### Step 2: the nonedges outside the square -/

/-- **Steps 2-3**: in `V(X) = V ⊔ {x, y, w}`, where `x` and `y` are adjacent to each other and to
every point of `V`, a nonedge `[a, b]` that does not lie in `V` contains `w`. -/
private theorem eq_or_eq_of_not_isEdge {V : Set E} {x y w a b : E}
    (ha : a ∈ insert x (insert y (insert w V))) (hb : b ∈ insert x (insert y (insert w V)))
    (hab : a ≠ b) (nab : ¬ IsEdge X a b) (hnot : ¬ (a ∈ V ∧ b ∈ V)) (exy : IsEdge X x y)
    (ex : ∀ s ∈ V, IsEdge X x s) (ey : ∀ s ∈ V, IsEdge X y s) : a = w ∨ b = w := by
  simp only [mem_insert_iff] at ha hb
  rcases ha with rfl | rfl | rfl | ha <;> rcases hb with rfl | rfl | rfl | hb <;>
    first
    | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hab | exact absurd exy nab
    | exact absurd exy.symm nab | exact absurd (ex _ hb) nab | exact absurd (ey _ hb) nab
    | exact absurd (ex _ ha).symm nab | exact absurd (ey _ ha).symm nab
    | exact absurd ⟨ha, hb⟩ hnot

/-! ### The nonedges and the facet of kind Z -/

/-- **Steps 0-3 of the paired square structure lemma**: let `X` be a polytope of dimension `4` with
seven vertices and seventeen edges, `Q₁ ≠ Q₂` facets with five vertices and five facets each, `C` a
square (rank `3`, four vertices) with `C ≤ Q₁`, `C ≤ Q₂`, and let `X` have two facets of kind S
(five vertices, eight edges), one of kind Z (five vertices, nine edges) and five tetrahedra. Then
there are points `x, y, w, u₁, u₂` such that
* (i) `x, y, w` are distinct and lie outside `C`;
* (ii) `V(X) = V(C) ⊔ {x, y, w}`;
* (iii) `V(Q₁) = V(C) ⊔ {x}` and `V(Q₂) = V(C) ⊔ {y}`;
* (iv) `u₁ ≠ u₂` are vertices other than `w`, and `[w, u₁]`, `[w, u₂]` are not edges;
* (v) every nonedge of `X` lies in `V(C)` or is `{w, u₁}` or `{w, u₂}` (so `[x, y]` is an edge);
* (vi) the facet `Z₀` of kind Z contains `x, y, w` and exactly two vertices of `C`.

The hypothesis `#S = 2` is not used in Steps 0-3. -/
theorem exists_nonEdges_of_shared_base_of_seventeen (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h17 : Nat.card {K : Face X // K.rank = 2} = 17)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂)
    (_hS : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 8} = 2)
    (hZ : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = 1)
    (hT : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4} = 5) :
    ∃ x y w u₁ u₂ : E,
      (x ∉ (C : Set E) ∧ y ∉ (C : Set E) ∧ w ∉ (C : Set E) ∧ x ≠ y ∧ x ≠ w ∧ y ≠ w) ∧
      extremePoints ℝ X = insert x (insert y (insert w (extremePoints ℝ (C : Set E)))) ∧
      (extremePoints ℝ (Q₁ : Set E) = insert x (extremePoints ℝ (C : Set E)) ∧
        extremePoints ℝ (Q₂ : Set E) = insert y (extremePoints ℝ (C : Set E))) ∧
      (u₁ ∈ extremePoints ℝ X ∧ u₂ ∈ extremePoints ℝ X ∧ u₁ ≠ u₂ ∧ u₁ ≠ w ∧ u₂ ≠ w ∧
        ¬ IsEdge X w u₁ ∧ ¬ IsEdge X w u₂) ∧
      (∀ a ∈ extremePoints ℝ X, ∀ b ∈ extremePoints ℝ X, a ≠ b → ¬ IsEdge X a b →
        (a ∈ extremePoints ℝ (C : Set E) ∧ b ∈ extremePoints ℝ (C : Set E)) ∨
          (a = w ∧ (b = u₁ ∨ b = u₂)) ∨ (b = w ∧ (a = u₁ ∨ a = u₂))) ∧
      ∃ Z₀ : Face X, Z₀.rank = 4 ∧ (extremePoints ℝ (Z₀ : Set E)).ncard = 5 ∧
        Nat.card {K : Face (Z₀ : Set E) // K.rank = 2} = 9 ∧
        x ∈ (Z₀ : Set E) ∧ y ∈ (Z₀ : Set E) ∧ w ∈ (Z₀ : Set E) ∧
        (extremePoints ℝ (Z₀ : Set E) ∩ extremePoints ℝ (C : Set E)).ncard = 2 := by
  classical
  have hVX := hX.extremePoints_finite
  have hVC : (extremePoints ℝ (C : Set E)).Finite :=
    (C.isFaceOf.polytopeSet hX).extremePoints_finite
  -- Step 0: the apices `x`, `y` and the seventh vertex `w`
  have hC₁' : C < Q₁ := lt_of_le_of_ne hC₁ fun h ↦ by rw [h] at hC; omega
  have hC₂' : C < Q₂ := lt_of_le_of_ne hC₂ fun h ↦ by rw [h] at hC; omega
  obtain ⟨x, hxX, hxC, hQx⟩ := exists_extremePoints_eq_insert hX hC₁' (by rw [hS₁.1, hC4])
  obtain ⟨y, hyX, hyC, hQy⟩ := exists_extremePoints_eq_insert hX hC₂' (by rw [hS₂.1, hC4])
  have hQ₁p : PolytopeSet (Q₁ : Set E) := Q₁.isFaceOf.polytopeSet hX
  have hQ₂p : PolytopeSet (Q₂ : Set E) := Q₂.isFaceOf.polytopeSet hX
  have hxy : x ≠ y := fun h ↦ hne <| SetLike.coe_injective <|
    hQ₁p.eq_of_extremePoints_eq hQ₂p (by rw [hQx, hQy, h])
  have hxC' : x ∉ extremePoints ℝ (C : Set E) := fun h ↦ hxC (extremePoints_subset h)
  have hyC' : y ∉ extremePoints ℝ (C : Set E) := fun h ↦ hyC (extremePoints_subset h)
  have hS6 : (insert x (insert y (extremePoints ℝ (C : Set E)))).ncard = 6 := by
    rw [ncard_insert_of_notMem (by simp [hxy, hxC']) (hVC.insert y),
      ncard_insert_of_notMem hyC' hVC, hC4]
  obtain ⟨w, hwX, hwS⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (s := insert x (insert y (extremePoints ℝ (C : Set E)))) (t := extremePoints ℝ X)
    (by rw [hS6, h7]; norm_num) ((hVC.insert y).insert x)
  simp only [mem_insert_iff, not_or] at hwS
  obtain ⟨hwx, hwy, hwC'⟩ := hwS
  have hwC : w ∉ (C : Set E) := fun h ↦ hwC' (mem_extremePoints_face.2 ⟨h, hwX⟩)
  have hVXeq :
      extremePoints ℝ X = insert x (insert y (insert w (extremePoints ℝ (C : Set E)))) := by
    symm
    refine eq_of_subset_of_ncard_le (insert_subset hxX (insert_subset hyX
      (insert_subset hwX (extremePoints_face_subset C)))) ?_ hVX
    rw [ncard_insert_of_notMem (by simp [hxy, Ne.symm hwx, hxC']) ((hVC.insert w).insert y),
      ncard_insert_of_notMem (by simp [Ne.symm hwy, hyC']) (hVC.insert w),
      ncard_insert_of_notMem hwC' hVC, hC4, h7]
  have hVXu : extremePoints ℝ X = {x, y, w} ∪ extremePoints ℝ (C : Set E) := by
    rw [hVXeq, insert_union, insert_union, singleton_union]
  have ex : ∀ s ∈ extremePoints ℝ (C : Set E), IsEdge X x s := fun _ hs ↦
    isEdge_of_extremePoints_eq_insert hX hC₁ hxC hQx hs
  have ey : ∀ s ∈ extremePoints ℝ (C : Set E), IsEdge X y s := fun _ hs ↦
    isEdge_of_extremePoints_eq_insert hX hC₂ hyC hQy hs
  -- Step 1: the facets
  have hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5 :=
    ncard_extremePoints_facet_le_five_of_shared_base hX h4 (by omega) hQ₁ hQ₂ hne hS₁ hS₂ hC hC4
      hC₁ hC₂ (by omega)
  have hCR : ∀ R : Face X, R.rank = 4 → R ≠ Q₁ → R ≠ Q₂ →
      (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E)).ncard ≤ 2 :=
    fun R hR hR₁ hR₂ ↦ ncard_extremePoints_inter_le_two_of_not_le hX hC fun hCR ↦
      (eq_or_eq_of_ridge_le hX (k := 2) h4 hC hQ₁ hQ₂ hne hC₁ hC₂ hR hCR).elim hR₁ hR₂
  have hQ8 : ∀ Q : Face X, Q.rank = 4 → (extremePoints ℝ (Q : Set E)).ncard = 5 →
      Nat.card {K : Face (Q : Set E) // K.rank = 3} = 5 →
      Nat.card {K : Face (Q : Set E) // K.rank = 2} = 8 := fun Q hQ h5 hf ↦ by
    have hQp : PolytopeSet (Q : Set E) := Q.isFaceOf.polytopeSet hX
    rcases (five_vertex_counts hQp (Face.finrank_vectorSpan_of_rank_eq_add_one Q (k := 3) hQ)
      h5).1 with ⟨h8, -⟩ | ⟨-, h6⟩
    · exact h8
    · omega
  have hxyw : ({x, y, w} : Set E).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hxy, Ne.symm hwx]), ncard_pair (Ne.symm hwy)]
  -- every facet of kind Z contains `x, y, w` and two vertices of `C` (2c)
  have hZall : ∀ R : Face X, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard = 5 →
      Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 →
      {x, y, w} ⊆ extremePoints ℝ (R : Set E) ∧
        (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E)).ncard = 2 := by
    intro R hR h5 h9
    have hR₁ : R ≠ Q₁ := fun h ↦ by
      have := hQ8 Q₁ hQ₁ hS₁.1 hS₁.2
      rw [h] at h9
      omega
    have hR₂ : R ≠ Q₂ := fun h ↦ by
      have := hQ8 Q₂ hQ₂ hS₂.1 hS₂.2
      rw [h] at h9
      omega
    exact subset_of_subset_union (hVXu ▸ extremePoints_face_subset R) (toFinite _)
      (R.isFaceOf.polytopeSet hX).extremePoints_finite (hCR R hR hR₁ hR₂) (by rw [hxyw, h5])
  have hZmem : ∀ R : Face X, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard = 5 →
      Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 →
      x ∈ extremePoints ℝ (R : Set E) ∧ y ∈ extremePoints ℝ (R : Set E) ∧
        w ∈ extremePoints ℝ (R : Set E) := fun R hR h5 h9 ↦ by
    have h := (hZall R hR h5 h9).1
    exact ⟨h (by simp), h (by simp), h (by simp)⟩
  obtain ⟨-, ⟨⟨Z₀, hZ₀, hZ5, hZ9⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 hZ
  -- Step 3: `[x, y]` is an edge
  have exy : IsEdge X x y := by
    by_contra nxy
    refine false_of_not_isEdge hX h4 hcap hT hxy hwx hwy nxy hwX (fun T hT4 hT4' ↦ ?_) hZmem
    by_contra hwT
    have hTQ₁ : T ≠ Q₁ := fun h ↦ by rw [h, hS₁.1] at hT4'; omega
    have hTQ₂ : T ≠ Q₂ := fun h ↦ by rw [h, hS₂.1] at hT4'; omega
    have hTsub : extremePoints ℝ (T : Set E) ⊆ {x, y} ∪ extremePoints ℝ (C : Set E) :=
      fun z hz ↦ by
        rcases (hVXu ▸ extremePoints_face_subset T hz :
            z ∈ ({x, y, w} : Set E) ∪ extremePoints ℝ (C : Set E)) with (rfl | rfl | rfl) | h
        · exact Or.inl (mem_insert _ _)
        · exact Or.inl (mem_insert_of_mem _ rfl)
        · exact absurd (extremePoints_subset hz) hwT
        · exact Or.inr h
    obtain ⟨hxyT, -⟩ := subset_of_subset_union hTsub (toFinite _)
      (T.isFaceOf.polytopeSet hX).extremePoints_finite (hCR T hT4 hTQ₁ hTQ₂)
      (by rw [ncard_pair hxy, hT4'])
    exact nxy (isEdge_of_tetrahedron hX hT4 hT4' (hxyT (mem_insert _ _))
      (hxyT (mem_insert_of_mem _ rfl)) hxy)
  -- Step 2: eight ordered nonedges, four of them inside `V(C)`
  have hN8 : (nonEdges X (extremePoints ℝ X)).ncard = 8 := by
    have := ncard_nonEdges_add hX
    rw [h17, h7] at this
    omega
  have hD4 : (nonEdges X (extremePoints ℝ (C : Set E))).ncard = 4 := by
    have hCp : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
    have := ncard_nonEdges_add hCp
    rw [hCp.natCard_polygon_edges (Face.finrank_vectorSpan_of_rank_eq_add_one C hC), hC4,
      nonEdges_face C] at this
    omega
  have hDN : nonEdges X (extremePoints ℝ (C : Set E)) ⊆ nonEdges X (extremePoints ℝ X) :=
    fun p ⟨h1, h2, h3, h⟩ ↦ ⟨extremePoints_face_subset C h1, extremePoints_face_subset C h2, h3, h⟩
  have hNfin : (nonEdges X (extremePoints ℝ X)).Finite :=
    (hVX.prod hVX).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  -- the non-neighbours of `w`
  set U := {u ∈ extremePoints ℝ X | u ≠ w ∧ ¬ IsEdge X w u} with hUdef
  have hUfin : U.Finite := hVX.subset fun _ h ↦ h.1
  have hcontain : ∀ a ∈ extremePoints ℝ X, ∀ b ∈ extremePoints ℝ X, a ≠ b → ¬ IsEdge X a b →
      ¬ (a ∈ extremePoints ℝ (C : Set E) ∧ b ∈ extremePoints ℝ (C : Set E)) → a = w ∨ b = w :=
    fun a ha b hb hab nab hnot ↦ eq_or_eq_of_not_isEdge (hVXeq ▸ ha) (hVXeq ▸ hb) hab nab hnot exy
      ex ey
  have hsplit : nonEdges X (extremePoints ℝ X) \ nonEdges X (extremePoints ℝ (C : Set E)) =
      (fun u ↦ (w, u)) '' U ∪ (fun u ↦ (u, w)) '' U := by
    ext ⟨a, b⟩
    simp only [mem_sdiff, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hab, nab⟩, hnD⟩
      rcases hcontain a ha b hb hab nab fun h ↦ hnD ⟨h.1, h.2, hab, nab⟩ with rfl | rfl
      · exact Or.inl ⟨b, ⟨hb, Ne.symm hab, nab⟩, rfl, rfl⟩
      · exact Or.inr ⟨a, ⟨ha, hab, fun h ↦ nab h.symm⟩, rfl, rfl⟩
    · rintro (⟨u, hu, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
      · exact ⟨⟨hwX, hu.1, Ne.symm hu.2.1, hu.2.2⟩, fun h ↦ hwC' h.1⟩
      · exact ⟨⟨hu.1, hwX, hu.2.1, fun h ↦ hu.2.2 h.symm⟩, fun h ↦ hwC' h.2.1⟩
  have hU2 : U.ncard = 2 := by
    have h := ncard_sdiff_add_ncard_of_subset hDN hNfin
    rw [hsplit, hN8, hD4, ncard_union_eq ?_ (hUfin.image _) (hUfin.image _),
      ncard_image_of_injective _ (Prod.mk_right_injective w),
      ncard_image_of_injective _ (Prod.mk_left_injective w)] at h
    · omega
    · rw [Set.disjoint_left]
      rintro _ ⟨u, -, rfl⟩ ⟨u', hu', h⟩
      exact hu'.2.1 (Prod.ext_iff.1 h).1
  obtain ⟨u₁, u₂, hu₁₂, hU⟩ := ncard_eq_two.1 hU2
  have hu₁ : u₁ ∈ U := hU ▸ mem_insert _ _
  have hu₂ : u₂ ∈ U := hU ▸ mem_insert_of_mem _ rfl
  have hUmem : ∀ u, u ∈ U → u = u₁ ∨ u = u₂ := fun u hu ↦ by
    rw [hU] at hu
    exact hu
  obtain ⟨hZxyw, hZC⟩ := hZall Z₀ hZ₀ hZ5 hZ9
  refine ⟨x, y, w, u₁, u₂, ⟨hxC, hyC, hwC, hxy, Ne.symm hwx, Ne.symm hwy⟩, hVXeq, ⟨hQx, hQy⟩,
    ⟨hu₁.1, hu₂.1, hu₁₂, hu₁.2.1, hu₂.2.1, hu₁.2.2, hu₂.2.2⟩, ?_, Z₀, hZ₀, hZ5, hZ9,
    extremePoints_subset (hZxyw (by simp)), extremePoints_subset (hZxyw (by simp)),
    extremePoints_subset (hZxyw (by simp)), hZC⟩
  -- (v): the nonedges
  intro a ha b hb hab nab
  by_cases hC2 : a ∈ extremePoints ℝ (C : Set E) ∧ b ∈ extremePoints ℝ (C : Set E)
  · exact Or.inl hC2
  rcases hcontain a ha b hb hab nab hC2 with rfl | rfl
  · exact Or.inr (Or.inl ⟨rfl, hUmem b ⟨hb, Ne.symm hab, nab⟩⟩)
  · exact Or.inr (Or.inr ⟨rfl, hUmem a ⟨ha, hab, fun h ↦ nab h.symm⟩⟩)

end PolytopeSet

end KalaiD5
