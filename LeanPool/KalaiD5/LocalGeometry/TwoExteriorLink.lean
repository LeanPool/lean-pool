/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.Geometry.PolygonLink
public import LeanPool.KalaiD5.LocalGeometry.TwoExteriorCounts

/-!
# Two exterior vertices of a facet: saturated links

This is part (g) of the two-exterior lemma, the saturated case `e = u + 1`. Parts (a)-(f), (h) are
in
`KalaiD5/LocalGeometry/TwoExterior.lean` and `TwoExteriorCounts.lean`.

Let `X` be a polytope of dimension `4`, `R` a facet and `x ≠ y` vertices with `V(X) \ R = {x, y}`;
`U` is the set of vertices of `R` adjacent to both `x` and `y`, written inline, and a facet `G` is
*remote* if `G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G`, also written inline.
Assume `e = u + 1` (`facetSurplus X = charge X + 1`) and `U ≠ ∅`.
* `PolytopeSet.natCard_remote_mem_eq_two`: every `a ∈ U` lies in exactly two remote facets. By
  (f) the number `t` of remote facets is `|U|`; the double count of the pairs `(a, G)` with
  `a ∈ U ∩ G` and `G` remote is `2t` (a remote facet has two vertices in `U`, (d)) and each
  `a ∈ U` is in at most two remote facets (e), so each is in exactly two.
* `PolytopeSet.remote_of_mem_two_exterior`: every facet containing `x` and `y` is remote. The
  facets containing the edge `[x, y]` are cyclically labelled `H_i` by
  `PolytopeSet.exists_polygonLink`; a remote facet exists (`t = |U| ≥ 1`) and contains `[x, y]`. If
  `H_i` is remote, the
  ridge `T = H_i ∩ H_{i+1}` has its vertices in `{x, y, c}` with `c ∈ U` a vertex of `H_i`, so a
  second remote facet through `c` (it exists, `r(c) = 2`) contains `T`; by (F1) it is `H_{i+1}`.
  Hence all `H_j` are remote.
* `PolytopeSet.isPyramid_polygonNeighbour_two_exterior`: a polygon neighbour `G` contains exactly
  one of `x`, `y` (both would make it remote, none would put `G` inside `R`), and then
  `V(G) = V(C) ⊔ {x}` for `C = G ∩ R`, so `G` is the pyramid over `C` with apex `x`
  (`exists_isPyramid_of_ncard_add_one`, the dimension-free form of the apex lemma).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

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

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq' (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

/-- A face of a polytope containing all its vertices in a convex set lies in that set. -/
private theorem coe_le_of_extremePoints_subset (hX : PolytopeSet X) (G : Face X) {S : Set E}
    (hS : Convex ℝ S) (h : extremePoints ℝ (G : Set E) ⊆ S) : (G : Set E) ⊆ S := by
  have hc := (G.isFaceOf.polytopeSet hX).convexHull_extremePoints
  exact fun z hz ↦ convexHull_min h hS (hc.ge hz)

/-! ### (g), first clause: exactly two remote facets through each vertex of `U` -/

/-- Under `e = u + 1`, the number `t` of remote facets is `|U|`. -/
private theorem natCard_remote_eq_ncard (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y})
    (hsat : facetSurplus X = charge X + 1) :
    Nat.card {G : Face X // G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G} =
      {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}.ncard := by
  have h := facetSurplus_sub_charge_two_exterior hX h4 hR hxy hext
  omega

/-- **(g)**: if `e = u + 1`, every vertex `a ∈ U` lies in exactly two remote
facets. By (f), `t = |U|`; the pairs `(a, G)` with `a ∈ U ∩ G` and `G` remote number `2t` (each
remote facet has two vertices in `U`) and each `a ∈ U` is in at most two remote facets (e), so
each is in exactly two. The hypothesis `_hU` is not needed. -/
theorem natCard_remote_mem_eq_two (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y})
    (hsat : facetSurplus X = charge X + 1)
    (_hU : {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}.Nonempty) {a : E}
    (ha : a ∈ {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}) :
    Nat.card {G : Face X // (G.rank = 4 ∧ G ≠ R ∧
      ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G) ∧ a ∈ (G : Set E)} = 2 := by
  classical
  set U := {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hUfin : U.Finite := (R.isFaceOf.polytopeSet hX).extremePoints_finite.subset (sep_subset _ _)
  have ht := natCard_remote_eq_ncard hX h4 hR hxy hext hsat
  set T : Finset (Face X) := Finset.univ.filter fun G : Face X ↦
    G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G with hT
  set Uf := hUfin.toFinset with hUf
  have hTcard : T.card = Uf.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ncard_eq_toFinset_card U hUfin] at ht
    exact ht
  -- each remote facet contains exactly two vertices of `U`
  have h1 : ∀ G ∈ T, (Uf.filter fun a ↦ a ∈ (G : Set E)).card = 2 := fun G hG ↦ by
    obtain ⟨hG4, hGR, hrem⟩ := (Finset.mem_filter.1 hG).2
    rw [← ncard_coe_finset, Finset.coe_filter]
    simp only [Uf, Set.Finite.mem_toFinset]
    exact (remote_spec hX h4 hR hxy hext hG4 hGR hrem).2.2.1
  -- the number of remote facets through each `a ∈ U`
  have hconv : ∀ b : E, Nat.card {G : Face X // (G.rank = 4 ∧ G ≠ R ∧
      ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G) ∧ b ∈ (G : Set E)} =
        (T.filter fun G : Face X ↦ b ∈ (G : Set E)).card := fun b ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun G ↦ by simp [T])
  have h2 : ∀ b ∈ Uf, (T.filter fun G : Face X ↦ b ∈ (G : Set E)).card ≤ 2 := fun b hb ↦ by
    rw [← hconv]
    exact natCard_remote_mem_le_two hX h4 hR hxy hext ((Set.Finite.mem_toFinset _).1 hb).1
  have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Uf) (t := T) (fun (a : E) (G : Face X) ↦ a ∈ (G : Set E))
  have hEq : ∑ b ∈ Uf, (T.filter fun G : Face X ↦ b ∈ (G : Set E)).card = ∑ _b ∈ Uf, 2 := by
    calc ∑ b ∈ Uf, (T.filter fun G : Face X ↦ b ∈ (G : Set E)).card
        = ∑ G ∈ T, (Uf.filter fun a ↦ a ∈ (G : Set E)).card := hsum
      _ = ∑ _G ∈ T, 2 := Finset.sum_congr rfl h1
      _ = ∑ _b ∈ Uf, 2 := by rw [Finset.sum_const, Finset.sum_const, hTcard]
  have := (Finset.sum_eq_sum_iff_of_le h2).1 hEq a ((Set.Finite.mem_toFinset _).2 ha)
  rw [hconv]
  exact this

/-! ### (g), second clause: every facet through `x` and `y` is remote -/

/-- A face of `X` containing `x` and `y` contains the edge `K = [x, y]`. -/
private theorem le_of_mem_of_mem {K H : Face X} {x y : E}
    (hK : (K : Set E) = segment ℝ x y) (hx : x ∈ (H : Set E)) (hy : y ∈ (H : Set E)) : K ≤ H :=
  fun _ hz ↦ H.isFaceOf.convex.segment_subset hx hy (hK ▸ hz)

/-- **(g)**: if `e = u + 1` and `U ≠ ∅`, every facet containing `x` and `y` is
remote. A remote facet exists (`t = |U| ≥ 1`) and contains the edge `[x, y]`. The facets
containing `[x, y]` are cyclically labelled `H_i` (`PolytopeSet.exists_polygonLink`). If
`H_i` is remote, a tetrahedron on `x`, `y` and `a, b ∈ U`, the ridge `T = H_i ∩ H_{i+1}` is a
proper face of `H_i`, so not both `a`, `b` are vertices of `T`; so `V(T) ⊆ {x, y, c}` with
`c ∈ {a, b} ⊆ U`. As `c` lies in exactly two remote facets, the other one, `G'`, contains `x`,
`y`, `c`, hence `T`, and by (F1) `G' = H_{i+1}`. Propagating along `ZMod q` reaches every `H_j`. -/
theorem remote_of_mem_two_exterior (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y})
    (hsat : facetSurplus X = charge X + 1)
    (hU : {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}.Nonempty)
    (G : Face X) (hG : G.rank = 4) (hx : x ∈ (G : Set E)) (hy : y ∈ (G : Set E)) :
    G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G := by
  obtain ⟨⟨hxX, hxR⟩, hyX, hyR⟩ := mem_of_two_exterior hext
  refine ⟨fun h ↦ hxR (h ▸ hx), ?_⟩
  set U := {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}
  -- the edge `[x, y]` and the cyclic labelling of the facets through it
  obtain ⟨K, hK2, hKseg⟩ := isEdge_of_two_exterior hX h4 hR hxy hext
  have hxK : x ∈ (K : Set E) := by rw [hKseg]; exact left_mem_segment ℝ x y
  have hyK : y ∈ (K : Set E) := by rw [hKseg]; exact right_mem_segment ℝ x y
  obtain ⟨hq3, -, e, he⟩ := hX.exists_polygonLink h4 (C := K) (by omega)
  generalize Nat.card {H : Face X // K ≤ H ∧ H.rank = 4} = q at hq3 e he
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  -- a remote facet exists and contains `[x, y]`
  have hUfin : U.Finite := (R.isFaceOf.polytopeSet hX).extremePoints_finite.subset (sep_subset _ _)
  have ht := natCard_remote_eq_ncard hX h4 hR hxy hext hsat
  have hUpos : 0 < U.ncard := (ncard_pos hUfin).2 hU
  obtain ⟨⟨G₀, hG₀⟩⟩ := (Nat.card_pos_iff.1 (by rw [ht]; exact hUpos :
    0 < Nat.card {G : Face X // G.rank = 4 ∧ G ≠ R ∧
      ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G})).1
  obtain ⟨hxG₀, hyG₀, -, -⟩ := remote_spec hX h4 hR hxy hext hG₀.1 hG₀.2.1 hG₀.2.2
  obtain ⟨i₀, hi₀⟩ := e.surjective ⟨G₀, le_of_mem_of_mem hKseg hxG₀ hyG₀, hG₀.1⟩
  -- remoteness propagates from `H_i` to `H_{i+1}`
  have step : ∀ i, ((e i).val.rank = 4 ∧ (e i).val ≠ R ∧
        ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ (e i).val) →
      ((e (i + 1)).val.rank = 4 ∧ (e (i + 1)).val ≠ R ∧
        ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ (e (i + 1)).val) := by
    intro i hi
    obtain ⟨hH4, hHR, hrem⟩ := hi
    obtain ⟨T, hKT, hT, hTeq⟩ := he i
    have hTH : T ≤ (e i).val := fun z hz ↦ (hTeq ▸ hz : z ∈ ((e i).val : Set E) ∩ (e (i + 1)).val).1
    have hTH' : T ≤ (e (i + 1)).val := fun z hz ↦ (hTeq ▸ hz : z ∈ ((e i).val : Set E) ∩ (e
      (i + 1)).val).2
    have hT3 : T.rank = 3 := by have := (e i).property.2; omega
    have hTne : T ≠ (e i).val := fun h ↦ by rw [h] at hT3; omega
    obtain ⟨a, b, hab, haU, hbU, -, hV, -⟩ :=
      exists_selectedEdge_of_remote hX h4 hR hxy hext hH4 hHR hrem
    have hxT : x ∈ (T : Set E) := hKT hxK
    have hyT : y ∈ (T : Set E) := hKT hyK
    -- `V(T) ⊆ V(H_i) = {x, y, a, b}`, and `a`, `b` are not both vertices of `T`
    have hVT : extremePoints ℝ (T : Set E) ⊆ {x, y, a, b} := fun v hv ↦ by
      obtain ⟨hvT, hvX⟩ := mem_extremePoints_face.1 hv
      rw [← hV]
      exact mem_extremePoints_face.2 ⟨hTH hvT, hvX⟩
    have hnot : ¬ (a ∈ extremePoints ℝ (T : Set E) ∧ b ∈ extremePoints ℝ (T : Set E)) := by
      rintro ⟨haT, hbT⟩
      have hsub : extremePoints ℝ ((e i).val : Set E) ⊆ (T : Set E) := by
        rw [hV]
        rintro v (rfl | rfl | rfl | rfl)
        exacts [hxT, hyT, mem_extremePoints_face.1 haT |>.1, mem_extremePoints_face.1 hbT |>.1]
      have hle : (e i).val ≤ T := coe_le_of_extremePoints_subset hX (e i).val T.isFaceOf.convex hsub
      exact hTne (le_antisymm hTH hle)
    obtain ⟨c, hcU, hcab, hVTc⟩ : ∃ c ∈ U, (c = a ∨ c = b) ∧
        extremePoints ℝ (T : Set E) ⊆ {x, y, c} := by
      by_cases haT : a ∈ extremePoints ℝ (T : Set E)
      · have hbT : b ∉ extremePoints ℝ (T : Set E) := fun h ↦ hnot ⟨haT, h⟩
        refine ⟨a, haU, Or.inl rfl, fun v hv ↦ ?_⟩
        rcases hVT hv with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (h ▸ hv) hbT
      · refine ⟨b, hbU, Or.inr rfl, fun v hv ↦ ?_⟩
        rcases hVT hv with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (h ▸ hv) haT
        · exact Or.inr (Or.inr h)
    have hcH : c ∈ ((e i).val : Set E) := by
      have : c ∈ extremePoints ℝ ((e i).val : Set E) := by
        rw [hV]
        rcases hcab with rfl | rfl
        exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
      exact this.1
    -- a second remote facet `G'` through `c`
    have hcard := natCard_remote_mem_eq_two hX h4 hR hxy hext hsat hU hcU
    obtain ⟨G', hG'ne, -⟩ := (Nat.card_eq_two_iff' (⟨(e i).val, ⟨hH4, hHR, hrem⟩, hcH⟩ :
      {G : Face X // (G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G) ∧
        c ∈ (G : Set E)})).1 hcard
    obtain ⟨⟨hG'4, hG'R, hG'rem⟩, hcG'⟩ := G'.property
    obtain ⟨hxG', hyG', -, -⟩ := remote_spec hX h4 hR hxy hext hG'4 hG'R hG'rem
    have hTG' : T ≤ G'.val := coe_le_of_extremePoints_subset hX T G'.val.isFaceOf.convex
        (fun v hv ↦ by
      rcases hVTc hv with rfl | rfl | rfl
      exacts [hxG', hyG', hcG'])
    have hH' : (e i).val ≠ (e (i + 1)).val := fun h ↦ by
      have := e.injective (Subtype.ext h)
      exact one_ne_zero (left_eq_add.1 this)
    have hHG' : (e i).val ≠ G'.val := fun h ↦ hG'ne (Subtype.ext h.symm)
    have heq := eq_of_le_facets hX h4 hT3 hTH hTG' hTH' hH4 hG'4 (e (i + 1)).property.2 hHG' hH'
    exact ⟨(e (i + 1)).property.2, heq ▸ hG'R, heq ▸ hG'rem⟩
  -- every `H_j` is remote
  have hall : ∀ k : ℕ, ((e (i₀ + k)).val.rank = 4 ∧ (e (i₀ + k)).val ≠ R ∧
      ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ (e (i₀ + k)).val) := fun k ↦ by
    induction k with
    | zero =>
      rw [Nat.cast_zero, add_zero, hi₀]
      exact hG₀
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact step _ ih
  obtain ⟨j, hj⟩ := e.surjective ⟨G, le_of_mem_of_mem hKseg hx hy, hG⟩
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (n := q) (j - i₀)
  have := hall k
  rw [hk, add_sub_cancel, hj] at this
  exact this.2.2

/-! ### (g), third clause: polygon neighbours are pyramids -/

/-- A polygon neighbour `G` of `R` containing `x` but not `y` is the pyramid with apex `x` over
`C = G ∩ R`: `V(G) = V(C) ⊔ {x}`, so `exists_isPyramid_of_ncard_add_one` gives a pyramid
whose apex is the vertex `x` outside `C`, and its base is `C` (`IsPyramid.eq_of_rank_eq_of_notMem`).
-/
private theorem isPyramid_of_mem_of_notMem (hX : PolytopeSet X) {R : Face X} {x y : E}
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) {G C : Face X} (hG : G.rank = 4)
    (hGR : G ≠ R) (hR : R.rank = 4) (hC : C.rank = 3) (hCR : C ≤ R) (hCG : C ≤ G)
    (hxG : x ∈ (G : Set E)) (hyG : y ∉ (G : Set E)) :
    IsPyramid (G : Set E) (C : Set E) x := by
  obtain ⟨⟨hxX, hxR⟩, -⟩ := mem_of_two_exterior hext
  have hGpoly : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hinter : (G : Set E) ∩ R = C :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hCG hCR (by omega) (by omega) hGR
  let C' : Face (G : Set E) := ⟨C, C.isFaceOf.of_subset G.isFaceOf hCG⟩
  have hC'3 : C'.rank = 3 := (Face.rank_eq_of_coe_eq (K := C') (L := C) rfl).trans hC
  have hG3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
    G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG
  have hC'r : C'.rank = finrank ℝ (vectorSpan ℝ (G : Set E)) := by rw [hC'3, hG3]
  -- `V(G) = V(C) ∪ {x}`
  have hxVC : x ∉ extremePoints ℝ (C : Set E) := fun h ↦ hxR (hCR (mem_extremePoints_face.1 h).1)
  have hV : extremePoints ℝ (G : Set E) = insert x (extremePoints ℝ (C : Set E)) := by
    refine Subset.antisymm (fun v hv ↦ ?_) (insert_subset ?_ fun v hv ↦ ?_)
    · obtain ⟨hvG, hvX⟩ := mem_extremePoints_face.1 hv
      by_cases hvR : v ∈ (R : Set E)
      · exact Or.inr (mem_extremePoints_face.2 ⟨hinter ▸ ⟨hvG, hvR⟩, hvX⟩)
      · rcases eq_or_eq_of_two_exterior hext hvX hvR with h | h
        · exact Or.inl h
        · exact absurd (h ▸ hvG) hyG
    · exact mem_extremePoints_face.2 ⟨hxG, hxX⟩
    · obtain ⟨hvC, hvX⟩ := mem_extremePoints_face.1 hv
      exact mem_extremePoints_face.2 ⟨hCG hvC, hvX⟩
  have hfinC := (C.isFaceOf.polytopeSet hX).extremePoints_finite
  have hcard : (extremePoints ℝ (C' : Set E)).ncard + 1 = (extremePoints ℝ (G : Set E)).ncard := by
    rw [hV, ncard_insert_of_notMem hxVC hfinC]
    rfl
  obtain ⟨a, haV, haC', R', hR'⟩ := hGpoly.exists_isPyramid_of_ncard_add_one hC'r hcard
  have hax : a = x := by
    rw [hV] at haV
    rcases haV with h | h
    · exact h
    · exact absurd (mem_extremePoints_face.1 h).1 haC'
  subst hax
  have hbase := hR'.eq_of_rank_eq_of_notMem C' (by rw [hC'3, hG3]) haC'
  rw [← hbase] at hR'
  exact hR'

/-- **(g)**: if `e = u + 1` and `U ≠ ∅`, every polygon neighbour `G` of `R`
(a facet `G ≠ R` sharing a `2`-face `C` with `R`) is the pyramid over `C` with apex `x` or with
apex `y`. `G` contains exactly one of `x`, `y`: both would make it remote
(`remote_of_mem_two_exterior`), against `C ≤ G`, and neither would put `V(G)` in `R`, so
`G ≤ R` and `G = R`. Then `V(G) = V(C) ⊔ {x}` and `exists_isPyramid_of_ncard_add_one` applies
in dimension three. -/
theorem isPyramid_polygonNeighbour_two_exterior (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y})
    (hsat : facetSurplus X = charge X + 1)
    (hU : {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}.Nonempty)
    (G C : Face X) (hG : G.rank = 4) (hGR : G ≠ R) (hC : C.rank = 3) (hCR : C ≤ R) (hCG : C ≤ G) :
    IsPyramid (G : Set E) (C : Set E) x ∨ IsPyramid (G : Set E) (C : Set E) y := by
  by_cases hxG : x ∈ (G : Set E)
  · by_cases hyG : y ∈ (G : Set E)
    · exact absurd hCG ((remote_of_mem_two_exterior hX h4 hR hxy hext hsat hU G hG hxG hyG).2
        C hC hCR)
    · exact Or.inl (isPyramid_of_mem_of_notMem hX hext hG hGR hR hC hCR hCG hxG hyG)
  · by_cases hyG : y ∈ (G : Set E)
    · have hext' : extremePoints ℝ X \ (R : Set E) = {y, x} := by rw [hext, Set.pair_comm]
      exact Or.inr (isPyramid_of_mem_of_notMem hX hext' hG hGR hR hC hCR hCG hyG hxG)
    · -- neither exterior vertex lies in `G`, so `G ⊆ R`
      exfalso
      refine hGR (eq_of_le_of_rank_eq' hX (A := G) (B := R) ?_ (hG.trans hR.symm))
      refine coe_le_of_extremePoints_subset hX G R.isFaceOf.convex fun v hv ↦ ?_
      obtain ⟨hvG, hvX⟩ := mem_extremePoints_face.1 hv
      by_contra hvR
      rcases eq_or_eq_of_two_exterior hext hvX hvR with rfl | rfl
      exacts [hxG hvG, hyG hvG]

end PolytopeSet

end KalaiD5
