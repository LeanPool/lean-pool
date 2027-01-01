/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareStructureAux
public import LeanPool.KalaiD5.LocalGeometry.SmallFacets

/-!
# Two square pyramids on a common square base at seven vertices: the labelling

Steps 0-2 of the proof of the paired-square covers lemma. The general helpers are in
`KalaiD5/LocalGeometry/PairedSquareStructureAux.lean`.

Setting (PS): `X` is a polytope of dimension `4` with seven vertices and eighteen edges (faces of
rank `2`), `Q₁ ≠ Q₂` are facets with five vertices and five facets each, and `C` is a square (rank
`3`, four vertices) with `C ≤ Q₁`, `C ≤ Q₂`: the face data of (SB). Write
`V(F)` for `extremePoints ℝ (F : Set E)`. The public result is
`PolytopeSet.exists_labelling_of_shared_base_of_ncard_eq_seven`, which labels the vertices
`V(X) = V(C) ⊔ {x, y, w}` with `V(Q₁) = V(C) ⊔ {x}` and `V(Q₂) = V(C) ⊔ {y}`, finds the third
nonedge `[a, b]` (either `{x, y}` or a pair through `w`), and describes the other facets with five
vertices.

* Step 0 (`exists_extremePoints_eq_insert`, `isEdge_of_extremePoints_eq_insert`,
  `eq_or_eq_of_ridge_le`): `V(C) ⊊ V(Q_i)`, so `Q_i` has one vertex outside `C`; the two apices
  differ (`PolytopeSet.eq_of_extremePoints_eq`); each apex is adjacent to every vertex of `C`; and
  `C` lies in exactly two facets, `Q₁`
  and `Q₂`.
* Step 1 (`ncard_nonEdges_add`, `exists_not_isEdge_of_ncard_eq_four`, `exists_third_nonEdge`): the
  ordered pairs of distinct vertices that are not edges number `7 · 6 - 2 · 18 = 6`; those inside
  `V(C)` number `4 · 3 - 2 · 4 = 4` (the polygon `C` has four edges, `natCard_polygon_edges`, and
  `nonEdges_face`), and every vertex of `C` has a non-neighbour in `C`. The remaining two ordered
  pairs are `(a, b)` and `(b, a)` for the third nonedge, which is not `{x, s}` or `{y, s}` with
  `s ∈ V(C)` by the apex edges.
* Step 2 (`ncard_extremePoints_inter_le_two_of_not_le`, `mem_of_subset_insert`,
  `isEdge_of_mem_face_of_ncard_eq_three`, `facet_counts_of_nonEdges`, `false_of_two_facets`): for a
  facet `R ∉ {Q₁, Q₂}` with five vertices, `R ∩ C` is a face of `X` below `C` and not `C`, so
  `|V(R) ∩ V(C)| ≤ 2` (2a; here directly through `R ∩ C`, so the apex edges lemma (c) is not
  needed),
  hence `V(R) = {x, y, w, s, s'}`; the face `R ∩ Q₁` has the three vertices `x, s, s'`, so it is a
  triangle and `[s, s']` is an edge; so only `{a, b}` can be a nonedge among the vertices of
  `R`, and `five_vertex_counts` forces `f₁(R) = 9`, `a, b ∈ R` and degree
  `4` at the three other vertices (2c). Two such facets would meet in a proper face containing
  `x, y, w, a, b`; it is a `2`-face of a facet of kind Z, hence a triangle
  (`ncard_extremePoints_twoFace_eq_three_of_nine`), and `[a, b]` would be an edge (2d).

The bound `f₀(X) ≤ 8` of (SB) is not needed: `f₀(X) = 7` is used directly. The facet counts
`f₂(Q_i) = 5` in `hS₁`, `hS₂` are kept, as in (SB), but Steps 0-2 use only `f₀(Q_i) = 5`.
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

/-- The vertices of the intersection of two faces of `X` are their common vertices
(`IsFaceOf.extremePoints_inter`). -/
private theorem extremePoints_inter_face (F G : Face X) :
    extremePoints ℝ ((F : Set E) ∩ G) = extremePoints ℝ (F : Set E) ∩ extremePoints ℝ (G : Set E) :=
  F.isFaceOf.extremePoints_inter G.isFaceOf

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

/-! ### Step 1: the third nonedge -/

/-- **Step 1**, the third nonedge: in `V(X) = V(C) ⊔ {x, y, w}`, where `x` and `y` are adjacent to
every vertex of `C`, a nonedge `[a', b']` that does not lie in `V(C)` is `{x, y}` or contains
`w`. -/
private theorem exists_third_nonEdge {V : Set E} {x y w a' b' : E}
    (ha' : a' ∈ insert x (insert y (insert w V))) (hb' : b' ∈ insert x (insert y (insert w V)))
    (hab' : a' ≠ b') (nab' : ¬ IsEdge X a' b') (hnot : ¬ (a' ∈ V ∧ b' ∈ V))
    (ex : ∀ s ∈ V, IsEdge X x s) (ey : ∀ s ∈ V, IsEdge X y s) :
    ∃ a b : E, ¬ IsEdge X a b ∧ ((a = x ∧ b = y) ∨ (a = w ∧ (b = x ∨ b = y ∨ b ∈ V))) := by
  simp only [mem_insert_iff] at ha' hb'
  rcases ha' with rfl | rfl | rfl | ha' <;> rcases hb' with rfl | rfl | rfl | hb'
  · exact absurd rfl hab'
  · exact ⟨_, _, nab', Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, fun h ↦ nab' h.symm, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  · exact absurd (ex _ hb') nab'
  · exact ⟨_, _, fun h ↦ nab' h.symm, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd rfl hab'
  · exact ⟨_, _, fun h ↦ nab' h.symm, Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
  · exact absurd (ey _ hb') nab'
  · exact ⟨_, _, nab', Or.inr ⟨rfl, Or.inl rfl⟩⟩
  · exact ⟨_, _, nab', Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
  · exact absurd rfl hab'
  · exact ⟨_, _, nab', Or.inr ⟨rfl, Or.inr (Or.inr hb')⟩⟩
  · exact absurd (ex _ ha').symm nab'
  · exact absurd (ey _ ha').symm nab'
  · exact ⟨_, _, fun h ↦ nab' h.symm, Or.inr ⟨rfl, Or.inr (Or.inr ha')⟩⟩
  · exact absurd ⟨ha', hb'⟩ hnot

/-! ### Step 2: the other facets -/

/-- **Step 2** (2c), on finite sets: if a set `A` of five points lies in `{x, y, w} ∪ B` and meets
`B` in at most two points, then `x, y, w ∈ A` and `A` meets `B` in exactly two points. -/
private theorem mem_of_subset_insert {α : Type*} {A B : Set α} {x y w : α}
    (hA : A ⊆ insert x (insert y (insert w B))) (hA5 : A.ncard = 5) (hB : (A ∩ B).ncard ≤ 2)
    (hfin : B.Finite) : x ∈ A ∧ y ∈ A ∧ w ∈ A ∧ (A ∩ B).ncard = 2 := by
  have hAfin : A.Finite := ((hfin.insert w).insert y |>.insert x).subset hA
  have hsub : A ⊆ (({x, y, w} : Set α) ∩ A) ∪ (A ∩ B) := fun z hz ↦ by
    rcases hA hz with rfl | rfl | rfl | h
    · exact Or.inl ⟨mem_insert _ _, hz⟩
    · exact Or.inl ⟨mem_insert_of_mem _ (mem_insert _ _), hz⟩
    · exact Or.inl ⟨mem_insert_of_mem _ (mem_insert_of_mem _ rfl), hz⟩
    · exact Or.inr ⟨hz, h⟩
  have h3 : ({x, y, w} : Set α).ncard ≤ 3 := by
    refine (ncard_insert_le _ _).trans ?_
    have := ncard_insert_le y ({w} : Set α)
    rw [ncard_singleton] at this
    omega
  have h1 := (ncard_le_ncard hsub ((toFinite _).union (hAfin.subset inter_subset_left))).trans
    (ncard_union_le _ _)
  have hc := ncard_le_ncard (inter_subset_left (s := ({x, y, w} : Set α)) (t := A))
  have h2 : ({x, y, w} : Set α).ncard ≤ (({x, y, w} : Set α) ∩ A).ncard := by omega
  have heq := eq_of_subset_of_ncard_le (inter_subset_left (s := ({x, y, w} : Set α)) (t := A)) h2
  have hmem : ∀ z ∈ ({x, y, w} : Set α), z ∈ A := fun z hz ↦ (heq.symm ▸ hz : z ∈ _ ∩ A).2
  exact ⟨hmem x (mem_insert _ _), hmem y (mem_insert_of_mem _ (mem_insert _ _)),
    hmem w (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)), by omega⟩

/-- **Step 2** (2c), the counts: let `R` be a face of rank `4` of `X` with five vertices in which
the only possible nonedge of `X` between vertices of `R` is `{a, b}`. Then `f₁(R) ≥ 9`, so
`f₁(R) = 9` (`five_vertex_counts`); the one missing pair is `{a, b}`, so `a, b ∈ V(R)`, and every
other vertex is adjacent in `R` to the four others. -/
private theorem facet_counts_of_nonEdges (hX : PolytopeSet X) {R : Face X} (hR : R.rank = 4)
    (hR5 : (extremePoints ℝ (R : Set E)).ncard = 5) {a b : E}
    (hnon : ∀ p ∈ extremePoints ℝ (R : Set E), ∀ q ∈ extremePoints ℝ (R : Set E), p ≠ q →
      ¬ IsEdge X p q → (p = a ∧ q = b) ∨ (p = b ∧ q = a)) :
    a ∈ extremePoints ℝ (R : Set E) ∧ b ∈ extremePoints ℝ (R : Set E) ∧
      Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 ∧
      ∀ v ∈ extremePoints ℝ (R : Set E), v ≠ a → v ≠ b →
        Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} = 4 := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have h3 := Face.finrank_vectorSpan_of_rank_eq_add_one R (k := 3) hR
  have hcnt := ncard_nonEdges_add hRp
  rw [hR5, nonEdges_face R] at hcnt
  have hsub : nonEdges X (extremePoints ℝ (R : Set E)) ⊆ {(a, b), (b, a)} := by
    rintro ⟨p, q⟩ ⟨hp, hq, hpq, h⟩
    rcases hnon p hp q hq hpq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ rfl
  have hpair : ({(a, b), (b, a)} : Set (E × E)).ncard ≤ 2 :=
    (ncard_insert_le _ _).trans (by rw [ncard_singleton])
  have hle := (ncard_le_ncard hsub (toFinite _)).trans hpair
  have h9 : Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 := by
    rcases (five_vertex_counts hRp h3 hR5).1 with ⟨h8, -⟩ | ⟨h9, -⟩ <;> omega
  have heq := eq_of_subset_of_ncard_le hsub (by omega) (toFinite _)
  have hab : (a, b) ∈ nonEdges X (extremePoints ℝ (R : Set E)) := heq ▸ mem_insert _ _
  refine ⟨hab.1, hab.2.1, h9, fun v hv hva hvb ↦ ?_⟩
  rw [hRp.natCard_edges_mem_eq_ncard_isEdge hv]
  have hset : {u | IsEdge (R : Set E) v u} = extremePoints ℝ (R : Set E) \ {v} := by
    ext u
    simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
    refine ⟨fun h ↦ ⟨h.mem_extremePoints_right, (isEdge_iff_isFaceOf_segment.1 h).1.symm⟩,
      fun ⟨hu, huv⟩ ↦ ?_⟩
    by_contra h
    have hmem : (v, u) ∈ nonEdges X (extremePoints ℝ (R : Set E)) := by
      rw [← nonEdges_face R]
      exact ⟨hv, hu, Ne.symm huv, h⟩
    rw [heq] at hmem
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h', -⟩ | ⟨h', -⟩
    exacts [hva h', hvb h']
  rw [hset, ncard_sdiff_singleton_of_mem hv, hR5]

/-- **Step 2** (2d): two distinct faces `R₁ ≠ R₂` of rank `4` of `X`, where `R₁` has five vertices
and nine edges, cannot both contain three distinct vertices `x, y, w` and a nonedge `[a, b]`. The
face `R₁ ∩ R₂` is a proper face of `R₁` with at least three vertices, so it is a `2`-face of `R₁`,
hence a triangle (`ncard_extremePoints_twoFace_eq_three_of_nine`), and `[a, b]` would be an edge. -/
private theorem false_of_two_facets (hX : PolytopeSet X) {R₁ R₂ : Face X} (hR₁ : R₁.rank = 4)
    (hR₂ : R₂.rank = 4) (hne : R₁ ≠ R₂) (h5 : (extremePoints ℝ (R₁ : Set E)).ncard = 5)
    (h9 : Nat.card {K : Face (R₁ : Set E) // K.rank = 2} = 9) {x y w a b : E}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) (hab : a ≠ b) (nab : ¬ IsEdge X a b)
    (hmem : ∀ z ∈ ({x, y, w, a, b} : Set E), z ∈ extremePoints ℝ X ∧ z ∈ (R₁ : Set E) ∧
      z ∈ (R₂ : Set E)) : False := by
  let K : Face X := ⟨(R₁ : Set E) ∩ R₂, R₁.isFaceOf.inter R₂.isFaceOf⟩
  have hKmem : ∀ z ∈ ({x, y, w, a, b} : Set E), z ∈ extremePoints ℝ (K : Set E) := fun z hz ↦
    mem_extremePoints_face.2 ⟨⟨(hmem z hz).2.1, (hmem z hz).2.2⟩, (hmem z hz).1⟩
  have hK1 : K ≤ R₁ := fun _ h ↦ h.1
  have hKlt : K < R₁ := lt_of_le_of_ne hK1 fun h ↦ hne <|
    eq_of_le_of_rank_eq hX (fun z hz ↦ by
      have : z ∈ (K : Set E) := by rw [h]; exact hz
      exact this.2) (by rw [hR₁, hR₂])
  have hKr := Face.rank_strictMono hX hKlt
  have hKfin := (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have h3le : 3 ≤ (extremePoints ℝ (K : Set E)).ncard := by
    have hsub : ({x, y, w} : Set E) ⊆ extremePoints ℝ (K : Set E) := by
      refine insert_subset (hKmem x (by simp)) (insert_subset (hKmem y (by simp)) ?_)
      exact singleton_subset_iff.2 (hKmem w (by simp))
    have := ncard_le_ncard hsub hKfin
    rwa [ncard_insert_of_notMem (by simp [hxy, hxw]), ncard_pair hyw] at this
  have hK3 : K.rank = 3 := by
    by_contra h
    have := Face.ncard_extremePoints_le_two hX K (by omega)
    omega
  let K' : Face (R₁ : Set E) := ⟨K, K.isFaceOf.of_subset R₁.isFaceOf hK1⟩
  have hR₁p : PolytopeSet (R₁ : Set E) := R₁.isFaceOf.polytopeSet hX
  have hK'3 : (extremePoints ℝ (K' : Set E)).ncard = 3 :=
    ncard_extremePoints_twoFace_eq_three_of_nine hR₁p
      (Face.finrank_vectorSpan_of_rank_eq_add_one R₁ (k := 3) hR₁) h5 h9 (C := K') hK3
  exact nab (isEdge_of_mem_face_of_ncard_eq_three hX hK3.le hK'3 (hKmem a (by simp))
    (hKmem b (by simp)) hab)

/-! ### The labelling -/

/-- **Steps 0-2** (the labelling): let `X` be a polytope of dimension
`4` with seven vertices and eighteen edges, `Q₁ ≠ Q₂` facets with five vertices and five facets
each, and `C` a square (rank `3`, four vertices) with `C ≤ Q₁`, `C ≤ Q₂`. Then there are points
`x, y, w, a, b` such that
* (i) `x, y, w` are distinct and lie outside `C`;
* (ii) `V(X) = V(C) ⊔ {x, y, w}`;
* (iii) `V(Q₁) = V(C) ⊔ {x}` and `V(Q₂) = V(C) ⊔ {y}`;
* (iv) every vertex `s` of `C` has a vertex `s' ≠ s` of `C` with `[s, s']` not an edge of `X`;
* (v) `[a, b]` is not an edge of `X`, and `(a, b) = (x, y)` or `a = w` and `b ∈ {x, y} ∪ V(C)`;
* (vi) every facet `R ∉ {Q₁, Q₂}` with five vertices contains `x, y, w, a, b`, shares exactly two
  vertices with `C`, has nine edges, and every vertex of `R` other than `a, b` lies in four edges of
  `R`;
* (vii) there is at most one such facet `R`.

The bound `f₀(X) ≤ 8` of (SB) follows from `f₀(X) = 7` and is not a hypothesis. -/
theorem exists_labelling_of_shared_base_of_ncard_eq_seven (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h18 : Nat.card {K : Face X // K.rank = 2} = 18)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) :
    ∃ x y w a b : E,
      (x ∉ (C : Set E) ∧ y ∉ (C : Set E) ∧ w ∉ (C : Set E) ∧ x ≠ y ∧ x ≠ w ∧ y ≠ w) ∧
      extremePoints ℝ X = insert x (insert y (insert w (extremePoints ℝ (C : Set E)))) ∧
      (extremePoints ℝ (Q₁ : Set E) = insert x (extremePoints ℝ (C : Set E)) ∧
        extremePoints ℝ (Q₂ : Set E) = insert y (extremePoints ℝ (C : Set E))) ∧
      (∀ s ∈ extremePoints ℝ (C : Set E), ∃ s' ∈ extremePoints ℝ (C : Set E), s' ≠ s ∧
        ¬ IsEdge X s s') ∧
      (¬ IsEdge X a b ∧ ((a = x ∧ b = y) ∨
        (a = w ∧ (b = x ∨ b = y ∨ b ∈ extremePoints ℝ (C : Set E))))) ∧
      (∀ R : Face X, R.rank = 4 → R ≠ Q₁ → R ≠ Q₂ → (extremePoints ℝ (R : Set E)).ncard = 5 →
        x ∈ (R : Set E) ∧ y ∈ (R : Set E) ∧ w ∈ (R : Set E) ∧ a ∈ (R : Set E) ∧
        b ∈ (R : Set E) ∧ (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E)).ncard = 2 ∧
        Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 ∧
        ∀ v ∈ extremePoints ℝ (R : Set E), v ≠ a → v ≠ b →
          Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} = 4) ∧
      Nat.card {R : Face X // R.rank = 4 ∧ R ≠ Q₁ ∧ R ≠ Q₂ ∧
        (extremePoints ℝ (R : Set E)).ncard = 5} ≤ 1 := by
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
  have ex : ∀ s ∈ extremePoints ℝ (C : Set E), IsEdge X x s := fun _ hs ↦
    isEdge_of_extremePoints_eq_insert hX hC₁ hxC hQx hs
  have ey : ∀ s ∈ extremePoints ℝ (C : Set E), IsEdge X y s := fun _ hs ↦
    isEdge_of_extremePoints_eq_insert hX hC₂ hyC hQy hs
  -- Step 1: six ordered nonedges, four of them inside `V(C)`
  have hN6 : (nonEdges X (extremePoints ℝ X)).ncard = 6 := by
    have := ncard_nonEdges_add hX
    rw [h18, h7] at this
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
  obtain ⟨⟨a', b'⟩, ⟨ha'X, hb'X, hab', nab'⟩, hab'D⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (s := nonEdges X (extremePoints ℝ (C : Set E))) (t := nonEdges X (extremePoints ℝ X))
    (by rw [hD4, hN6]; norm_num) (hNfin.subset hDN)
  rw [hVXeq] at ha'X hb'X
  obtain ⟨a, b, nab, hab⟩ := exists_third_nonEdge ha'X hb'X hab' nab'
    (fun h ↦ hab'D ⟨h.1, h.2, hab', nab'⟩) ex ey
  have haX : a ∈ extremePoints ℝ X := by
    rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hxX, hwX]
  have hbX : b ∈ extremePoints ℝ X := by
    rcases hab with ⟨-, rfl⟩ | ⟨-, rfl | rfl | hb⟩
    exacts [hyX, hxX, hyX, extremePoints_face_subset C hb]
  have haC : a ∉ extremePoints ℝ (C : Set E) := by
    rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hxC', hwC']
  have hab_ne : a ≠ b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | hb⟩
    exacts [hxy, hwx, hwy, fun h ↦ hwC' (h ▸ hb)]
  -- the nonedges of `X` are the diagonals of `C` and `{a, b}`
  have hND : nonEdges X (extremePoints ℝ X) \ nonEdges X (extremePoints ℝ (C : Set E)) =
      {(a, b), (b, a)} := by
    symm
    refine eq_of_subset_of_ncard_le ?_ ?_ hNfin.sdiff
    · refine insert_subset ⟨⟨haX, hbX, hab_ne, nab⟩, fun h ↦ haC h.1⟩
        (singleton_subset_iff.2 ⟨⟨hbX, haX, hab_ne.symm, fun h ↦ nab h.symm⟩, fun h ↦ haC h.2.1⟩)
    · rw [ncard_sdiff hDN (hNfin.subset hDN), hN6, hD4, ncard_pair (by simp [hab_ne])]
  have key : ∀ p ∈ extremePoints ℝ X, ∀ q ∈ extremePoints ℝ X, p ≠ q → ¬ IsEdge X p q →
      (p ∈ extremePoints ℝ (C : Set E) ∧ q ∈ extremePoints ℝ (C : Set E)) ∨
        (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
    intro p hp q hq hpq npq
    by_cases hpqC : p ∈ extremePoints ℝ (C : Set E) ∧ q ∈ extremePoints ℝ (C : Set E)
    · exact Or.inl hpqC
    have hmem : (p, q) ∈ nonEdges X (extremePoints ℝ X) \
        nonEdges X (extremePoints ℝ (C : Set E)) :=
      ⟨⟨hp, hq, hpq, npq⟩, fun h ↦ hpqC ⟨h.1, h.2.1⟩⟩
    rw [hND] at hmem
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem
    exact Or.inr hmem
  -- Step 2: the other facets with five vertices
  have hvi : ∀ R : Face X, R.rank = 4 → R ≠ Q₁ → R ≠ Q₂ →
      (extremePoints ℝ (R : Set E)).ncard = 5 →
      x ∈ extremePoints ℝ (R : Set E) ∧ y ∈ extremePoints ℝ (R : Set E) ∧
        w ∈ extremePoints ℝ (R : Set E) ∧
        (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E)).ncard = 2 ∧
        a ∈ extremePoints ℝ (R : Set E) ∧ b ∈ extremePoints ℝ (R : Set E) ∧
        Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 ∧
        ∀ v ∈ extremePoints ℝ (R : Set E), v ≠ a → v ≠ b →
          Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} = 4 := by
    intro R hR hR₁ hR₂ hR5
    have hCR : ¬ C ≤ R := fun hCR ↦
      (eq_or_eq_of_ridge_le hX (k := 2) h4 hC hQ₁ hQ₂ hne hC₁ hC₂ hR hCR).elim hR₁ hR₂
    obtain ⟨hxR, hyR, hwR, h2⟩ := mem_of_subset_insert (hVXeq ▸ extremePoints_face_subset R) hR5
      (ncard_extremePoints_inter_le_two_of_not_le hX hC hCR) hVC
    obtain ⟨s, s', hss', hRC⟩ := ncard_eq_two.1 h2
    -- for the face `R ∩ Q₁` with the three vertices `x, s, s'`
    let K : Face X := ⟨(R : Set E) ∩ Q₁, R.isFaceOf.inter Q₁.isFaceOf⟩
    have hKV : extremePoints ℝ (K : Set E) = {x, s, s'} := by
      change extremePoints ℝ ((R : Set E) ∩ Q₁) = _
      rw [extremePoints_inter_face R Q₁, hQx, inter_comm, insert_inter_of_mem hxR, inter_comm,
        hRC]
    have hsC : s ∈ extremePoints ℝ (C : Set E) := by
      have : s ∈ extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E) := by
        rw [hRC]; exact mem_insert s {s'}
      exact this.2
    have hs'C : s' ∈ extremePoints ℝ (C : Set E) := by
      have : s' ∈ extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E) := by
        rw [hRC]; exact mem_insert_of_mem s rfl
      exact this.2
    have hK3 : (extremePoints ℝ (K : Set E)).ncard = 3 := by
      rw [hKV, ncard_insert_of_notMem, ncard_pair hss']
      rintro (rfl | rfl)
      exacts [hxC' hsC, hxC' hs'C]
    have hKlt : K < Q₁ := lt_of_le_of_ne (fun _ h ↦ h.2) fun h ↦ hR₁ <| (eq_of_le_of_rank_eq hX
      (fun z hz ↦ by
        have : z ∈ (K : Set E) := by rw [h]; exact hz
        exact this.1) (by rw [hR, hQ₁])).symm
    have hKr := Face.rank_strictMono hX hKlt
    have ess' : IsEdge X s s' := isEdge_of_mem_face_of_ncard_eq_three hX (by omega) hK3
      (by rw [hKV]; simp) (by rw [hKV]; simp) hss'
    -- only `{a, b}` can be a nonedge among the vertices of `R`
    have hnon : ∀ p ∈ extremePoints ℝ (R : Set E), ∀ q ∈ extremePoints ℝ (R : Set E), p ≠ q →
        ¬ IsEdge X p q → (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
      intro p hp q hq hpq npq
      rcases key p (extremePoints_face_subset R hp) q (extremePoints_face_subset R hq) hpq npq with
        ⟨hpC, hqC⟩ | h
      · have hp' : p ∈ ({s, s'} : Set E) := hRC ▸ ⟨hp, hpC⟩
        have hq' : q ∈ ({s, s'} : Set E) := hRC ▸ ⟨hq, hqC⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hp' hq'
        rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
        exacts [absurd rfl hpq, absurd ess' npq, absurd ess'.symm npq, absurd rfl hpq]
      · exact h
    obtain ⟨haR, hbR, h9, hdeg⟩ := facet_counts_of_nonEdges hX hR hR5 hnon
    exact ⟨hxR, hyR, hwR, h2, haR, hbR, h9, hdeg⟩
  refine ⟨x, y, w, a, b, ⟨hxC, hyC, hwC, hxy, Ne.symm hwx, Ne.symm hwy⟩, hVXeq, ⟨hQx, hQy⟩,
    fun s hs ↦ exists_not_isEdge_of_ncard_eq_four hX hC hC4 hs, ⟨nab, hab⟩,
    fun R hR hR₁ hR₂ hR5 ↦ ?_, ?_⟩
  · obtain ⟨hxR, hyR, hwR, h2, haR, hbR, h9, hdeg⟩ := hvi R hR hR₁ hR₂ hR5
    exact ⟨extremePoints_subset hxR, extremePoints_subset hyR, extremePoints_subset hwR,
      extremePoints_subset haR, extremePoints_subset hbR, h2, h9, hdeg⟩
  -- (vii): two such facets would meet in a triangle containing `a` and `b`
  have : Subsingleton {R : Face X // R.rank = 4 ∧ R ≠ Q₁ ∧ R ≠ Q₂ ∧
      (extremePoints ℝ (R : Set E)).ncard = 5} := by
    refine ⟨fun ⟨R₁, hR₁, h₁₁, h₁₂, h₁5⟩ ⟨R₂, hR₂, h₂₁, h₂₂, h₂5⟩ ↦ Subtype.ext ?_⟩
    by_contra hne'
    obtain ⟨hx₁, hy₁, hw₁, -, ha₁, hb₁, h9, -⟩ := hvi R₁ hR₁ h₁₁ h₁₂ h₁5
    obtain ⟨hx₂, hy₂, hw₂, -, ha₂, hb₂, -⟩ := hvi R₂ hR₂ h₂₁ h₂₂ h₂5
    refine false_of_two_facets hX hR₁ hR₂ hne' h₁5 h9 hxy (Ne.symm hwx) (Ne.symm hwy) hab_ne nab
      fun z hz ↦ ?_
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hxX, extremePoints_subset hx₁, extremePoints_subset hx₂⟩
    · exact ⟨hyX, extremePoints_subset hy₁, extremePoints_subset hy₂⟩
    · exact ⟨hwX, extremePoints_subset hw₁, extremePoints_subset hw₂⟩
    · exact ⟨haX, extremePoints_subset ha₁, extremePoints_subset ha₂⟩
    · exact ⟨hbX, extremePoints_subset hb₁, extremePoints_subset hb₂⟩
  exact Finite.card_le_one_iff_subsingleton.2 this

end PolytopeSet

end KalaiD5
