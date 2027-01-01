/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Geometry.Exposed
public import LeanPool.KalaiD5.Geometry.VertexCut
public import LeanPool.KalaiD5.LocalGeometry.OmittedPairs
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Two exterior vertices of a facet

This file proves parts (a)-(e) of the two-exterior lemma. The counts (f) and the prism case (h)
are in `KalaiD5/LocalGeometry/TwoExteriorCounts.lean`; part (g) is in
`KalaiD5/LocalGeometry/TwoExteriorLink.lean`.

Let `X` be a polytope of dimension `4`, `R` a facet (a face of rank `4`) and `x ≠ y` vertices with
`V(X) \ R = {x, y}`, the *exterior vertices* of `R`. Write `U` for the set of vertices `a` of `R`
with `[x, a]` and `[y, a]` edges. A facet `G ≠ R` is a *polygon neighbour* of `R` if some face of
rank `3` (a `2`-face) lies in `G` and in `R`, and *remote* if no `2`-face of `R` lies in `G`. These
are written inline in the statements; no definition is introduced.
* (a) `PolytopeSet.isEdge_of_two_exterior`: `[x, y]` is an edge. A functional `φ` exposing `R`
  (`IsFaceOf.exists_eq_argmax`) has `φ < max φ` exactly at `x` and `y`; by the connected vertex
  cut `PolytopeSet.reflTransGen_isEdge_of_lt` for `-φ` the first step of a path from `x` to
  `y` is an edge from `x` to an exterior vertex other than `x`.
* (b) `PolytopeSet.isEdge_exterior_of_mem`: every vertex `a` of `R` has an exterior neighbour, by
  the neighbour step `PolytopeSet.exists_isEdge_lt` for `-φ`.
* (c) `PolytopeSet.natCard_polygonNeighbours`: `G ↦ G ∩ R` is a bijection from the polygon
  neighbours onto the `2`-faces of `R` (any facet `R` of a four-polytope). A `2`-face lies in
  exactly two facets (`natCard_facets_ge_ridge`, (F1)), which meet in it
  (`Face.coe_inter_eq_of_rank_eq_add_one`).
* (d) `PolytopeSet.exists_selectedEdge_of_remote`: a remote facet `G` meets `R` in a face of rank
  at most `2`, hence in at most two vertices, and has at least four vertices, all in
  `(G ∩ R) ∪ {x, y}`. So `G` is the tetrahedron on `x`, `y` and an edge `[a, b] = G ∩ R`, and
  `a, b ∈ U` by `isEdge_of_ncard_extremePoints_eq`. `PolytopeSet.natCard_remote_le_choose`:
  `G ↦ U ∩ G = {a, b}` is injective, as `V(G) = {x, y} ∪ (U ∩ G)`.
* (e) `PolytopeSet.natCard_remote_mem_le_two`: three remote facets through a vertex `a` of `R` would
  share the three vertices `x, y, a`, against `ncard_extremePoints_inter_inter_le_two` (F3).
  `PolytopeSet.natCard_remote_le_ncard`: double count of the pairs `(a, G)` with `a ∈ U ∩ G`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Step 0: the exposing functional and the exterior vertices -/

/-- A nonempty face `R` of a polytope `X` is the level set `{φ = m}` of a functional with
`φ ≤ m` on `X`. -/
private theorem exists_dual_le_mem_iff (hX : PolytopeSet X) {R : Face X}
    (hne : (R : Set E).Nonempty) :
    ∃ (φ : Dual ℝ E) (m : ℝ), (∀ z ∈ X, φ z ≤ m) ∧ ∀ z ∈ X, (z ∈ (R : Set E) ↔ φ z = m) := by
  obtain ⟨ψ, hψ⟩ := IsFaceOf.exists_eq_argmax hX R.isFaceOf hne
  have hmem : ∀ z, z ∈ (R : Set E) ↔ z ∈ X ∧ ∀ w ∈ X, ψ w ≤ ψ z := fun z ↦ by
    change z ∈ R.carrier ↔ _
    rw [hψ]
    rfl
  obtain ⟨r, hr⟩ := hne
  obtain ⟨hrX, hrmax⟩ := (hmem r).1 hr
  refine ⟨ψ, ψ r, hrmax, fun z hz ↦ ⟨fun hzR ↦ ?_, fun h ↦ (hmem z).2 ⟨hz, fun w hw ↦ ?_⟩⟩⟩
  · exact le_antisymm (hrmax z hz) (((hmem z).1 hzR).2 r hrX)
  · rw [h]
    exact hrmax w hw

/-- The vertices of a face `G` of `X` are the vertices of `X` in `G`. -/
private theorem mem_extremePoints_face {G : Face X} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ X := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- The exterior vertices are vertices of `X` outside `R`. -/
private theorem mem_of_two_exterior {R : Face X} {x y : E}
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    (x ∈ extremePoints ℝ X ∧ x ∉ (R : Set E)) ∧ (y ∈ extremePoints ℝ X ∧ y ∉ (R : Set E)) := by
  have hx : x ∈ extremePoints ℝ X \ (R : Set E) := by rw [hext]; exact Or.inl rfl
  have hy : y ∈ extremePoints ℝ X \ (R : Set E) := by rw [hext]; exact Or.inr rfl
  exact ⟨hx, hy⟩

/-- A vertex of `X` outside `R` is `x` or `y`. -/
private theorem eq_or_eq_of_two_exterior {R : Face X} {x y : E}
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) {v : E} (hv : v ∈ extremePoints ℝ X)
    (hvR : v ∉ (R : Set E)) : v = x ∨ v = y := by
  have h : v ∈ extremePoints ℝ X \ (R : Set E) := ⟨hv, hvR⟩
  rw [hext] at h
  exact h

/-! ### (a), (b): the exterior edge and the exterior neighbours -/

/-- **(a)**: the two exterior vertices `x`, `y` of a facet `R` span an edge.
By the connected vertex cut for a functional exposing `R`. -/
theorem isEdge_of_two_exterior (hX : PolytopeSet X) (_h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    IsEdge X x y := by
  obtain ⟨φ, m, hle, hiff⟩ := exists_dual_le_mem_iff hX (R.nonempty_of_rank_eq_add_one hR)
  obtain ⟨⟨hxX, hxR⟩, hyX, hyR⟩ := mem_of_two_exterior hext
  -- the exterior vertices are exactly the vertices with `-m < -φ`
  have hlt : ∀ v ∈ extremePoints ℝ X, v ∉ (R : Set E) → -m < (-φ) v := fun v hv hvR ↦ by
    have h1 := hle v (extremePoints_subset hv)
    have h2 : φ v ≠ m := fun h ↦ hvR ((hiff v (extremePoints_subset hv)).2 h)
    rw [LinearMap.neg_apply, neg_lt_neg_iff]
    exact lt_of_le_of_ne h1 h2
  have hpath := reflTransGen_isEdge_of_lt hX (-φ) (-m) hxX hyX (hlt x hxX hxR) (hlt y hyX hyR)
  rcases hpath.cases_head with h | ⟨c, ⟨hxc, -, hc⟩, -⟩
  · exact absurd h hxy
  have hcX := hxc.mem_extremePoints_right
  have hcR : c ∉ (R : Set E) := fun hcR ↦ by
    rw [LinearMap.neg_apply, (hiff c (extremePoints_subset hcX)).1 hcR] at hc
    exact lt_irrefl _ hc
  rcases eq_or_eq_of_two_exterior hext hcX hcR with rfl | rfl
  · exact absurd rfl (isEdge_iff_isFaceOf_segment.1 hxc).1
  · exact hxc

/-- **(b)**: every vertex of the facet `R` is adjacent to an exterior vertex.
By the neighbour step `exists_isEdge_lt` for a functional exposing `R`. -/
theorem isEdge_exterior_of_mem (hX : PolytopeSet X) (_h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (_hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) {a : E}
    (ha : a ∈ extremePoints ℝ (R : Set E)) : IsEdge X a x ∨ IsEdge X a y := by
  obtain ⟨φ, m, hle, hiff⟩ := exists_dual_le_mem_iff hX (R.nonempty_of_rank_eq_add_one hR)
  obtain ⟨⟨hxX, hxR⟩, -⟩ := mem_of_two_exterior hext
  obtain ⟨haR, haX⟩ := mem_extremePoints_face.1 ha
  have hxm : φ x < m := lt_of_le_of_ne (hle x (extremePoints_subset hxX))
    fun h ↦ hxR ((hiff x (extremePoints_subset hxX)).2 h)
  have ham : φ a = m := (hiff a (extremePoints_subset haX)).1 haR
  obtain ⟨w, haw, hw⟩ := exists_isEdge_lt hX haX (-φ) hxX (by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_lt_neg_iff, ham]
    exact hxm)
  have hwX := haw.mem_extremePoints_right
  have hwR : w ∉ (R : Set E) := fun hwR ↦ by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, ham,
      (hiff w (extremePoints_subset hwX)).1 hwR] at hw
    exact lt_irrefl _ hw
  rcases eq_or_eq_of_two_exterior hext hwX hwR with rfl | rfl
  exacts [Or.inl haw, Or.inr haw]

/-! ### (c): polygon neighbours -/

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

/-- (F1): a face of rank `3` of a four-polytope lies in no three distinct faces of rank `4`. Public
for `KalaiD5/LocalGeometry/TwoExteriorLink.lean`. -/
theorem eq_of_le_facets (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {C G₁ G₂ G₃ : Face X} (hC : C.rank = 3) (h₁ : C ≤ G₁) (h₂ : C ≤ G₂) (h₃ : C ≤ G₃)
    (hr₁ : G₁.rank = 4) (hr₂ : G₂.rank = 4) (hr₃ : G₃.rank = 4) (h12 : G₁ ≠ G₂) (h13 : G₁ ≠ G₃) :
    G₂ = G₃ := by
  by_contra h23
  have hc := hX.natCard_facets_ge_ridge (k := 2) h4 C hC
  have := hX.finite_face
  have hsub : ({G₁, G₂, G₃} : Set (Face X)) ⊆ {F | C ≤ F ∧ F.rank = 2 + 2} := by
    rintro F (rfl | rfl | rfl)
    exacts [⟨h₁, hr₁⟩, ⟨h₂, hr₂⟩, ⟨h₃, hr₃⟩]
  have h3 := ncard_le_ncard hsub (toFinite _)
  rw [ncard_eq_three.2 ⟨G₁, G₂, G₃, h12, h13, h23, rfl⟩, ← Nat.card_coe_set_eq] at h3
  have : Nat.card {F : Face X | C ≤ F ∧ F.rank = 2 + 2} = 2 := hc
  omega

/-- (F1): a face of rank `3` of a four-polytope lies in a face of rank `4` other than `R`. -/
private theorem exists_facet_ne (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {C : Face X} (hC : C.rank = 3) (R : Face X) : ∃ G : Face X, C ≤ G ∧ G.rank = 4 ∧ G ≠ R := by
  obtain ⟨G₁, G₂, hne, -⟩ := Nat.card_eq_two_iff.1 (hX.natCard_facets_ge_ridge (k := 2) h4 C hC)
  by_cases h : G₁.val = R
  · exact ⟨G₂.val, G₂.property.1, G₂.property.2, fun h' ↦ hne (Subtype.ext (h.trans h'.symm))⟩
  · exact ⟨G₁.val, G₁.property.1, G₁.property.2, h⟩

/-- The face `G ∩ R` of `X`. -/
private def interFace (G R : Face X) : Face X :=
  ⟨(G : Set E) ∩ R, G.isFaceOf.inter R.isFaceOf⟩

/-- **(c)**: the polygon neighbours of a facet `R` of a four-polytope (the faces
`G ≠ R` of rank `4` sharing with `R` a face of rank `3`) correspond to the faces of rank `3` of `R`,
by `G ↦ G ∩ R`. -/
theorem natCard_polygonNeighbours (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) :
    Nat.card {G : Face X // G.rank = 4 ∧ G ≠ R ∧ ∃ C : Face X, C.rank = 3 ∧ C ≤ R ∧ C ≤ G} =
      Nat.card {C : Face (R : Set E) // C.rank = 3} := by
  -- a polygon neighbour meets `R` in its common `2`-face
  have hinter : ∀ {G C : Face X}, G.rank = 4 → G ≠ R → C.rank = 3 → C ≤ R → C ≤ G →
      interFace G R = C := fun hG hGR hC hCR hCG ↦ SetLike.coe_injective
    (Face.coe_inter_eq_of_rank_eq_add_one hX hCG hCR (by omega) (by omega) hGR)
  rw [Face.natCard_rank_eq R 3]
  refine Nat.card_congr (Equiv.ofBijective (fun G ↦ ⟨interFace G.val R, inter_subset_right, ?_⟩)
    ⟨?_, ?_⟩)
  · obtain ⟨hG, hGR, C, hC, hCR, hCG⟩ := G.property
    rw [hinter hG hGR hC hCR hCG, hC]
  · rintro ⟨G, hG, hGR, C, hC, hCR, hCG⟩ ⟨G', hG', hG'R, C', hC', hC'R, hC'G'⟩ h
    have hGC := hinter hG hGR hC hCR hCG
    have hG'C : interFace G' R = C := by
      rw [← hGC]
      exact congrArg Subtype.val h.symm
    have hCG' : C ≤ G' := fun z hz ↦ ((hG'C ▸ hz : z ∈ interFace G' R)).1
    exact Subtype.ext (eq_of_le_facets hX h4 hC hCR hCG hCG' hR hG hG' hGR.symm hG'R.symm)
  · rintro ⟨C, hCR, hC⟩
    obtain ⟨G, hCG, hG, hGR⟩ := exists_facet_ne hX h4 hC R
    exact ⟨⟨G, hG, hGR, C, hC, hCR, hCG⟩, Subtype.ext (hinter hG hGR hC hCR hCG)⟩

/-! ### (d): remote facets are tetrahedra over selected edges -/

/-- A face of rank at most `2` of a polytope has at most two vertices (counts of vertices in
faces of low rank). -/
private theorem ncard_extremePoints_le_two (hX : PolytopeSet X) (K : Face X) (hK : K.rank ≤ 2) :
    (extremePoints ℝ (K : Set E)).ncard ≤ 2 := by
  rcases (show K.rank = 0 ∨ K.rank = 1 ∨ K.rank = 2 by omega) with h | h | h
  · rw [(Face.rank_eq_zero_iff K).1 h, extremePoints_empty, ncard_empty]
    omega
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hX K).1 h
    rw [hv, extremePoints_singleton, ncard_singleton]
    omega
  · obtain ⟨v, -, w, -, -, hvw⟩ := (Face.rank_eq_two_iff hX K).1 h
    rw [hvw, extremePoints_segment]
    exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])

/-- **(d)**: a remote facet `G` of `R` (a face of rank `4`, other than `R`,
containing no face of rank `3` of `R`) is the tetrahedron on `x`, `y` and an edge `[a, b] = G ∩ R`
with `a, b ∈ U`, the *selected edge* of `G`. -/
theorem exists_selectedEdge_of_remote (hX : PolytopeSet X) (_h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (_hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) {G : Face X} (hG : G.rank = 4) (hGR : G ≠ R)
    (hrem : ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G) :
    ∃ a b, a ≠ b ∧ a ∈ {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a} ∧
      b ∈ {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a} ∧ IsEdge X a b ∧
      extremePoints ℝ (G : Set E) = {x, y, a, b} ∧ (G : Set E) ∩ R = segment ℝ a b := by
  obtain ⟨⟨-, hxR⟩, -, hyR⟩ := mem_of_two_exterior hext
  set K := interFace G R
  have hKG : K ≤ G := fun _ h ↦ h.1
  have hKR : K ≤ R := fun _ h ↦ h.2
  -- `K = G ∩ R` has rank at most `2`
  have hKne : K ≠ R := fun h ↦ hGR (eq_of_le_of_rank_eq hX (h ▸ hKG) (hR.trans hG.symm)).symm
  have hKlt := Face.rank_strictMono hX (lt_of_le_of_ne hKR hKne)
  have hK3 : K.rank ≠ 3 := fun h ↦ hrem K h hKR hKG
  have hVK := ncard_extremePoints_le_two hX K (by omega)
  have hKpoly : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  have hfinK := hKpoly.extremePoints_finite
  -- `V(G) ⊆ {x, y} ∪ V(K)`
  have hsub : extremePoints ℝ (G : Set E) ⊆ insert x (insert y (extremePoints ℝ (K : Set E))) := by
    intro v hv
    obtain ⟨hvG, hvX⟩ := mem_extremePoints_face.1 hv
    by_cases hvR : v ∈ (R : Set E)
    · exact Or.inr (Or.inr (mem_extremePoints_face.2 ⟨⟨hvG, hvR⟩, hvX⟩))
    · rcases eq_or_eq_of_two_exterior hext hvX hvR with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  -- `G` has dimension `3`, hence at least four vertices
  have hGpoly : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hG3 := G.finrank_vectorSpan_of_rank_eq_add_one hG
  have hG4 : finrank ℝ (vectorSpan ℝ (G : Set E)) + 1 ≤ (extremePoints ℝ (G : Set E)).ncard :=
    hGpoly.finrank_vectorSpan_add_one_le_ncard (G.nonempty_of_rank_eq_add_one hG)
  rw [hG3] at hG4
  have hfin' := (hfinK.insert y).insert x
  have hcard : (insert x (insert y (extremePoints ℝ (K : Set E)))).ncard ≤
      (extremePoints ℝ (K : Set E)).ncard + 2 :=
    (ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_insert_le _ _) 1)
  have hle := ncard_le_ncard hsub hfin'
  have hK2 : (extremePoints ℝ (K : Set E)).ncard = 2 := by omega
  have hGeq := eq_of_subset_of_ncard_le hsub (by omega) hfin'
  obtain ⟨a, b, hab, hVab⟩ := ncard_eq_two.1 hK2
  rw [hVab] at hGeq
  have hGn : (extremePoints ℝ (G : Set E)).ncard = finrank ℝ (vectorSpan ℝ (G : Set E)) + 1 := by
    rw [hG3]; omega
  have hKseg : (K : Set E) = segment ℝ a b := by
    rw [← hKpoly.convexHull_extremePoints, hVab, convexHull_pair]
  -- the vertices `a`, `b` of `K` lie in `U`
  have hU : ∀ c ∈ extremePoints ℝ (K : Set E),
      c ∈ {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a} := by
    intro c hc
    obtain ⟨⟨hcG, hcR⟩, hcX⟩ := mem_extremePoints_face.1 hc
    have hcG' : c ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_face.2 ⟨hcG, hcX⟩
    have hxG : x ∈ extremePoints ℝ (G : Set E) := by rw [hGeq]; exact Or.inl rfl
    have hyG : y ∈ extremePoints ℝ (G : Set E) := by rw [hGeq]; exact Or.inr (Or.inl rfl)
    refine ⟨mem_extremePoints_face.2 ⟨hcR, hcX⟩, ?_, ?_⟩
    · exact (isEdge_face_iff G hxG.1 hcG).1 (isEdge_of_ncard_extremePoints_eq hGpoly hGn hxG hcG'
        fun h ↦ hxR (h ▸ hcR))
    · exact (isEdge_face_iff G hyG.1 hcG).1 (isEdge_of_ncard_extremePoints_eq hGpoly hGn hyG hcG'
        fun h ↦ hyR (h ▸ hcR))
  refine ⟨a, b, hab, hU a (by rw [hVab]; exact Or.inl rfl), hU b (by rw [hVab]; exact Or.inr rfl),
    ⟨K, (K.rank_eq_two_iff_of_coe_eq_segment hKseg).2 hab, hKseg⟩, hGeq, hKseg⟩

/-- A remote facet `G` contains `x` and `y`, and `U ∩ G` is a two-element set with
`V(G) = {x, y} ∪ (U ∩ G)`. Public for `KalaiD5/LocalGeometry/TwoExteriorLink.lean`. -/
theorem remote_spec (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) {G : Face X} (hG : G.rank = 4)
    (hGR : G ≠ R) (hrem : ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G) :
    x ∈ (G : Set E) ∧ y ∈ (G : Set E) ∧
      ({a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a} ∩ G).ncard = 2 ∧
      extremePoints ℝ (G : Set E) = insert x (insert y
        ({a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a} ∩ G)) := by
  obtain ⟨a, b, hab, haU, hbU, -, hV, -⟩ :=
    exists_selectedEdge_of_remote hX h4 hR hxy hext hG hGR hrem
  obtain ⟨⟨-, hxR⟩, -, hyR⟩ := mem_of_two_exterior hext
  have hmem : ∀ c, c ∈ extremePoints ℝ (G : Set E) → c ∈ (G : Set E) := fun c hc ↦ hc.1
  have hUG : {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a} ∩ G = {a, b} := by
    refine Subset.antisymm (fun c ⟨hcU, hcG⟩ ↦ ?_) ?_
    · have hcV : c ∈ extremePoints ℝ (G : Set E) :=
        mem_extremePoints_face.2 ⟨hcG, (mem_extremePoints_face.1 hcU.1).2⟩
      have hcR := (mem_extremePoints_face.1 hcU.1).1
      rw [hV] at hcV
      rcases hcV with rfl | rfl | hc
      · exact absurd hcR hxR
      · exact absurd hcR hyR
      · exact hc
    · rintro c (rfl | rfl)
      · exact ⟨haU, hmem c (by rw [hV]; exact Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨hbU, hmem c (by rw [hV]; exact Or.inr (Or.inr (Or.inr rfl)))⟩
  refine ⟨hmem x (by rw [hV]; exact Or.inl rfl), hmem y (by rw [hV]; exact Or.inr (Or.inl rfl)),
    by rw [hUG, ncard_pair hab], by rw [hUG, hV]⟩

/-- **(d)**: there are at most `C(|U|, 2)` remote facets, since a remote facet
is determined by its selected edge. -/
theorem natCard_remote_le_choose (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    Nat.card {G : Face X // G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G} ≤
      {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}.ncard.choose 2 := by
  classical
  set U := {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hUfin : U.Finite := (R.isFaceOf.polytopeSet hX).extremePoints_finite.subset (sep_subset _ _)
  let S : Face X → Finset E := fun G ↦ hUfin.toFinset.filter (· ∈ (G : Set E))
  have hS : ∀ G, (S G : Set E) = U ∩ G := fun G ↦ by
    simp only [S, Finset.coe_filter, Set.Finite.mem_toFinset]
    rfl
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ncard_eq_toFinset_card U hUfin,
    ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn S (fun G hG ↦ ?_) (fun G hG G' hG' h ↦ ?_)
  · obtain ⟨hG4, hGR, hrem⟩ := (Finset.mem_filter.1 hG).2
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [← ncard_coe_finset, hS]
    exact (remote_spec hX h4 hR hxy hext hG4 hGR hrem).2.2.1
  · obtain ⟨hG4, hGR, hrem⟩ := (Finset.mem_filter.1 hG).2
    obtain ⟨hG'4, hG'R, hrem'⟩ := (Finset.mem_filter.1 hG').2
    have hUG : U ∩ G = U ∩ G' := by rw [← hS, ← hS, h]
    have hV : extremePoints ℝ (G : Set E) = extremePoints ℝ (G' : Set E) := by
      rw [(remote_spec hX h4 hR hxy hext hG4 hGR hrem).2.2.2,
        (remote_spec hX h4 hR hxy hext hG'4 hG'R hrem').2.2.2, hUG]
    exact SetLike.coe_injective ((G.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq
      (G'.isFaceOf.polytopeSet hX) hV)

/-! ### (e): at most two remote facets through a vertex -/

/-- **(e)**: a vertex of `R` lies in at most two remote facets. Three of them
would share the three vertices `x`, `y`, `a`, against (F3),
`ncard_extremePoints_inter_inter_le_two`. -/
theorem natCard_remote_mem_le_two (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) {a : E}
    (ha : a ∈ extremePoints ℝ (R : Set E)) :
    Nat.card {G : Face X // (G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G) ∧
      a ∈ (G : Set E)} ≤ 2 := by
  have := hX.finite_face
  have := Fintype.ofFinite {G : Face X // (G.rank = 4 ∧ G ≠ R ∧
    ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G) ∧ a ∈ (G : Set E)}
  rw [Nat.card_eq_fintype_card]
  by_contra! h
  obtain ⟨G₁, G₂, G₃, h12, h13, h23⟩ := Fintype.two_lt_card_iff.1 h
  obtain ⟨⟨-, hxR⟩, -, hyR⟩ := mem_of_two_exterior hext
  obtain ⟨haR, haX⟩ := mem_extremePoints_face.1 ha
  -- `x`, `y` and `a` are vertices of each `Gᵢ`
  have hmem : ∀ G : {G : Face X // (G.rank = 4 ∧ G ≠ R ∧
      ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G) ∧ a ∈ (G : Set E)},
      ({x, y, a} : Set E) ⊆ extremePoints ℝ (G.val : Set E) := by
    rintro ⟨G, ⟨hG, hGR, hrem⟩, haG⟩
    obtain ⟨hxG, hyG, -, hV⟩ := remote_spec hX h4 hR hxy hext hG hGR hrem
    rintro c (rfl | rfl | rfl)
    · rw [hV]; exact Or.inl rfl
    · rw [hV]; exact Or.inr (Or.inl rfl)
    · exact mem_extremePoints_face.2 ⟨haG, haX⟩
  have h3 := ncard_extremePoints_inter_inter_le_two hX h4 G₁.property.1.1 G₂.property.1.1
      G₃.property.1.1
    (fun h ↦ h12 (Subtype.ext h)) (fun h ↦ h13 (Subtype.ext h)) (fun h ↦ h23 (Subtype.ext h))
  have hsub : ({x, y, a} : Set E) ⊆ extremePoints ℝ (G₁.val : Set E) ∩
      extremePoints ℝ (G₂.val : Set E) ∩ extremePoints ℝ (G₃.val : Set E) :=
    subset_inter (subset_inter (hmem G₁) (hmem G₂)) (hmem G₃)
  have hfin : (extremePoints ℝ (G₁.val : Set E) ∩ extremePoints ℝ (G₂.val : Set E) ∩
      extremePoints ℝ (G₃.val : Set E)).Finite :=
    ((G₁.val.isFaceOf.polytopeSet hX).extremePoints_finite.inter_of_left _).inter_of_left _
  have h3' := ncard_le_ncard hsub hfin
  rw [ncard_eq_three.2 ⟨x, y, a, hxy, fun h ↦ hxR (h ▸ haR), fun h ↦ hyR (h ▸ haR), rfl⟩] at h3'
  omega

/-- **(e)**: there are at most `|U|` remote facets. Each remote facet contains
two vertices of `U`, and each vertex of `U` lies in at most two remote facets. -/
theorem natCard_remote_le_ncard (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    Nat.card {G : Face X // G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G} ≤
      {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}.ncard := by
  classical
  set U := {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hUfin : U.Finite := (R.isFaceOf.polytopeSet hX).extremePoints_finite.subset (sep_subset _ _)
  set T : Finset (Face X) := Finset.univ.filter fun G : Face X ↦
    G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G
  set Uf := hUfin.toFinset
  -- each remote facet contains two vertices of `U`
  have h1 : ∀ G ∈ T, 2 ≤ (Uf.filter fun a ↦ a ∈ (G : Set E)).card := fun G hG ↦ by
    obtain ⟨hG4, hGR, hrem⟩ := (Finset.mem_filter.1 hG).2
    rw [← ncard_coe_finset, Finset.coe_filter]
    simp only [Uf, Set.Finite.mem_toFinset]
    exact (remote_spec hX h4 hR hxy hext hG4 hGR hrem).2.2.1.ge
  -- each vertex of `U` lies in at most two remote facets
  have h2 : ∀ a ∈ Uf, (T.filter fun G : Face X ↦ a ∈ (G : Set E)).card ≤ 2 := fun a ha ↦ by
    have hle := natCard_remote_mem_le_two hX h4 hR hxy hext
      ((Set.Finite.mem_toFinset _).1 ha).1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hle
    refine le_of_eq_of_le (congrArg Finset.card (Finset.ext fun G ↦ ?_)) hle
    simp [T]
  have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Uf) (t := T) (fun (a : E) (G : Face X) ↦ a ∈ (G : Set E))
  have hT : 2 * T.card ≤ 2 * Uf.card :=
    calc 2 * T.card = ∑ _G ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ G ∈ T, (Uf.filter fun a ↦ a ∈ (G : Set E)).card := Finset.sum_le_sum h1
      _ = ∑ a ∈ Uf, (T.filter fun G : Face X ↦ a ∈ (G : Set E)).card := hsum.symm
      _ ≤ ∑ _a ∈ Uf, 2 := Finset.sum_le_sum h2
      _ = 2 * Uf.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hTU : T.card ≤ Uf.card := by omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ncard_eq_toFinset_card U hUfin]
  exact hTU

end PolytopeSet

end KalaiD5
