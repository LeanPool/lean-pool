/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Counting.SlackBudget
public import LeanPool.KalaiD5.LocalGeometry.PrismFaces
public import LeanPool.KalaiD5.LocalGeometry.TwoExterior

/-!
# Two exterior vertices of a facet: the counts

Parts (a)-(e) are in `KalaiD5/LocalGeometry/TwoExterior.lean`.

Let `X` be a polytope of dimension `4`, `R` a facet and `x ≠ y` vertices with
`V(X) \ R = {x, y}`; `U` is the set of vertices of `R` adjacent to both `x` and `y`, and `t` is the
number of remote facets (faces `G ≠ R` of rank `4` containing no face of rank `3` of `R`), both
written inline. `f_i(·)` is the number of faces of rank `i + 1`.
* (f) `PolytopeSet.natCard_edges_two_exterior`: `f_1(X) = f_1(R) + f_0(R) + |U| + 1`. An edge of
  `X` lies in `R`, or contains `x` or `y`; the edges at `x` are the edges to `y` (part (a)) and to
  the neighbours of `x` in `R` (`natCard_edges_mem_eq_ncard_isEdge`), and every vertex of `R` is a
  neighbour of `x` or of `y` (part (b)), of both exactly on `U`.
  `PolytopeSet.natCard_facets_two_exterior`: `f_3(X) = f_2(R) + t + 1`, as every facet is `R`, a
  polygon neighbour (part (c)) or remote.
  `PolytopeSet.facetSurplus_sub_charge_two_exterior`: `e - u - 1 = t - |U|` in `ℤ`, with
  `f_0(X) = f_0(R) + 2` and Euler's relation for `R` (`euler_three`).
* (h) `PolytopeSet.counts_of_prism_two_exterior`: if `R` has the type of the prism
  `Δ₂ × Δ₁`, its counts `(6, 9, 5)` (`CombEquiv.prism_faces`) give `f_0(X) = 8`, `u = |U|`
  and `e = t + 1`.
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

/-- Step 0 of the two-exterior-vertex analysis: `f_0(X) = f_0(R) + 2`. -/
private theorem ncard_extremePoints_two_exterior (hX : PolytopeSet X) {R : Face X} {x y : E}
    (hxy : x ≠ y) (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    (extremePoints ℝ X).ncard = (extremePoints ℝ (R : Set E)).ncard + 2 := by
  have hVR : extremePoints ℝ X ∩ R = extremePoints ℝ (R : Set E) := by
    ext w
    rw [mem_extremePoints_face, mem_inter_iff, and_comm]
  have h := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ X) (R : Set E)
    hX.extremePoints_finite
  rw [hext, ncard_pair hxy, hVR] at h
  omega

/-! ### (f): the counts -/

/-- **(f)**: `f_1(X) = f_1(R) + f_0(R) + |U| + 1`, where `U` is the set of
vertices of `R` adjacent to both exterior vertices. -/
theorem natCard_edges_two_exterior (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    Nat.card {K : Face X // K.rank = 2} = Nat.card {K : Face (R : Set E) // K.rank = 2} +
      (extremePoints ℝ (R : Set E)).ncard +
        {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}.ncard + 1 := by
  have := hX.finite_face
  obtain ⟨⟨hxX, hxR⟩, hyX, hyR⟩ := mem_of_two_exterior hext
  have hxy' := isEdge_of_two_exterior hX h4 hR hxy hext
  set U := {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}
  have hVRfin : (extremePoints ℝ (R : Set E)).Finite :=
    (R.isFaceOf.polytopeSet hX).extremePoints_finite
  -- the neighbours of `x` and of `y` in `R`
  set Nx := {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a}
  set Ny := {a ∈ extremePoints ℝ (R : Set E) | IsEdge X y a}
  have hN : ∀ {v w : E}, v ∈ extremePoints ℝ X → v ∉ (R : Set E) → w ∉ (R : Set E) →
      IsEdge X v w → (v = x ∧ w = y) ∨ (v = y ∧ w = x) →
      {z | IsEdge X v z} = insert w {a ∈ extremePoints ℝ (R : Set E) | IsEdge X v a} := by
    intro v w hv hvR hwR hvw hvw'
    refine Subset.antisymm (fun z hz ↦ ?_) (insert_subset hvw fun z hz ↦ hz.2)
    have hzX := IsEdge.mem_extremePoints_right hz
    by_cases hzR : z ∈ (R : Set E)
    · exact Or.inr ⟨mem_extremePoints_face.2 ⟨hzR, hzX⟩, hz⟩
    · have hzv : v ≠ z := (isEdge_iff_isFaceOf_segment.1 hz).1
      rcases eq_or_eq_of_two_exterior hext hzX hzR with rfl | rfl <;>
        rcases hvw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [absurd rfl hzv, Or.inl rfl, Or.inl rfl, absurd rfl hzv]
  have hNx := hN hxX hxR hyR hxy' (Or.inl ⟨rfl, rfl⟩)
  have hNy := hN hyX hyR hxR hxy'.symm (Or.inr ⟨rfl, rfl⟩)
  have hunion : Nx ∪ Ny = extremePoints ℝ (R : Set E) := by
    refine Subset.antisymm (union_subset (sep_subset _ _) (sep_subset _ _)) fun a ha ↦ ?_
    rcases isEdge_exterior_of_mem hX h4 hR hxy hext ha with h | h
    exacts [Or.inl ⟨ha, h.symm⟩, Or.inr ⟨ha, h.symm⟩]
  have hinter : Nx ∩ Ny = U := by
    ext a
    exact ⟨fun ⟨⟨ha, hx⟩, _, hy⟩ ↦ ⟨ha, hx, hy⟩, fun ⟨ha, hx, hy⟩ ↦ ⟨⟨ha, hx⟩, ha, hy⟩⟩
  have hNxy : Nx.ncard + Ny.ncard = (extremePoints ℝ (R : Set E)).ncard + U.ncard := by
    rw [← ncard_union_add_ncard_inter Nx Ny (hVRfin.subset (sep_subset _ _))
      (hVRfin.subset (sep_subset _ _)), hunion, hinter]
  -- the edges at `x`, at `y`, and in `R`
  set Ax : Set (Face X) := {K | K.rank = 2 ∧ x ∈ (K : Set E)}
  set Ay : Set (Face X) := {K | K.rank = 2 ∧ y ∈ (K : Set E)}
  set AR : Set (Face X) := {K | (K : Set E) ⊆ R ∧ K.rank = 2}
  have hdeg : ∀ {v w : E}, v ∈ extremePoints ℝ X → w ∉ (R : Set E) →
      {z | IsEdge X v z} = insert w {a ∈ extremePoints ℝ (R : Set E) | IsEdge X v a} →
      {K : Face X | K.rank = 2 ∧ v ∈ (K : Set E)}.ncard =
        {a ∈ extremePoints ℝ (R : Set E) | IsEdge X v a}.ncard + 1 := by
    intro v w hv hwR h
    rw [← Nat.card_coe_set_eq]
    change Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} = _
    rw [hX.natCard_edges_mem_eq_ncard_isEdge hv, h,
      ncard_insert_of_notMem (s := {a ∈ extremePoints ℝ (R : Set E) | IsEdge X v a})
        (fun hw ↦ hwR hw.1.1) (hVRfin.subset (sep_subset _ _))]
  have hAx : Ax.ncard = Nx.ncard + 1 := hdeg hxX hyR hNx
  have hAy : Ay.ncard = Ny.ncard + 1 := hdeg hyX hxR hNy
  -- the only edge at `x` and `y` is `[x, y]`
  have hAxy : (Ax ∩ Ay).ncard = 1 := by
    obtain ⟨Kxy, hKxy, hKxyseg⟩ := hxy'
    refine ncard_eq_one.2 ⟨Kxy, Subset.antisymm (fun K ⟨⟨hK, hxK⟩, _, hyK⟩ ↦ ?_) ?_⟩
    · have hle : Kxy ≤ K := fun z hz ↦ by
        have hz' : z ∈ (Kxy : Set E) := hz
        rw [hKxyseg] at hz'
        exact K.isFaceOf.convex.segment_subset hxK hyK hz'
      exact (hle.lt_or_eq.resolve_left fun hlt ↦ by
        have := Face.rank_strictMono hX hlt; omega).symm
    · have hx : x ∈ (Kxy : Set E) := by rw [hKxyseg]; exact left_mem_segment ℝ x y
      have hy : y ∈ (Kxy : Set E) := by rw [hKxyseg]; exact right_mem_segment ℝ x y
      exact singleton_subset_iff.2 ⟨⟨hKxy, hx⟩, hKxy, hy⟩
  have hAR : AR.ncard = Nat.card {K : Face (R : Set E) // K.rank = 2} := by
    rw [Face.natCard_rank_eq R 2, ← Nat.card_coe_set_eq]
    rfl
  -- every edge lies in `R` or contains an exterior vertex, not both
  have hall : {K : Face X | K.rank = 2} = AR ∪ (Ax ∪ Ay) := by
    refine Subset.antisymm (fun K hK ↦ ?_) (union_subset (fun K hK ↦ hK.2)
      (union_subset (fun K hK ↦ hK.1) fun K hK ↦ hK.1))
    by_cases hxK : x ∈ (K : Set E)
    · exact Or.inr (Or.inl ⟨hK, hxK⟩)
    by_cases hyK : y ∈ (K : Set E)
    · exact Or.inr (Or.inr ⟨hK, hyK⟩)
    obtain ⟨v, hv, w, hw, -, hvw⟩ := (Face.rank_eq_two_iff hX K).1 hK
    have hin : ∀ z ∈ extremePoints ℝ X, z ∈ (K : Set E) → z ∈ (R : Set E) := fun z hz hzK ↦ by
      by_contra hzR
      rcases eq_or_eq_of_two_exterior hext hz hzR with rfl | rfl
      exacts [hxK hzK, hyK hzK]
    have hvR := hin v hv (hvw ▸ left_mem_segment ℝ v w)
    have hwR := hin w hw (hvw ▸ right_mem_segment ℝ v w)
    exact Or.inl ⟨hvw ▸ R.isFaceOf.convex.segment_subset hvR hwR, hK⟩
  have hdisj : Disjoint AR (Ax ∪ Ay) := by
    refine disjoint_left.2 fun K hK h ↦ ?_
    rcases h with ⟨-, hxK⟩ | ⟨-, hyK⟩
    exacts [hxR (hK.1 hxK), hyR (hK.1 hyK)]
  have hcard : Nat.card {K : Face X // K.rank = 2} = {K : Face X | K.rank = 2}.ncard :=
    Nat.card_coe_set_eq {K : Face X | K.rank = 2}
  have hu := ncard_union_add_ncard_inter Ax Ay
  rw [hcard, hall, ncard_union_eq hdisj, hAR]
  omega

/-- **(f)**: `f_3(X) = f_2(R) + t + 1`, where `t` is the number of remote facets:
every facet is `R`, a polygon neighbour (part (c)) or remote. -/
theorem natCard_facets_two_exterior (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (_hxy : x ≠ y)
    (_hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    Nat.card {K : Face X // K.rank = 4} = Nat.card {K : Face (R : Set E) // K.rank = 3} +
      Nat.card {G : Face X // G.rank = 4 ∧ G ≠ R ∧
        ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G} + 1 := by
  have := hX.finite_face
  rw [← natCard_polygonNeighbours hX h4 hR]
  set PN : Set (Face X) := {G | G.rank = 4 ∧ G ≠ R ∧ ∃ C : Face X, C.rank = 3 ∧ C ≤ R ∧ C ≤ G}
  set RM : Set (Face X) := {G | G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G}
  have hall : {K : Face X | K.rank = 4} = insert R (PN ∪ RM) := by
    ext G
    refine ⟨fun hG ↦ ?_, ?_⟩
    · by_cases hGR : G = R
      · exact Or.inl hGR
      by_cases h : ∃ C : Face X, C.rank = 3 ∧ C ≤ R ∧ C ≤ G
      · exact Or.inr (Or.inl ⟨hG, hGR, h⟩)
      · exact Or.inr (Or.inr ⟨hG, hGR, fun C hC hCR hCG ↦ h ⟨C, hC, hCR, hCG⟩⟩)
    · rintro (rfl | h | h)
      exacts [hR, h.1, h.1]
  have hdisj : Disjoint PN RM :=
    disjoint_left.2 fun G ⟨_, _, C, hC, hCR, hCG⟩ ⟨_, _, h⟩ ↦ h C hC hCR hCG
  have hRnot : R ∉ PN ∪ RM := by
    rintro (h | h)
    exacts [h.2.1 rfl, h.2.1 rfl]
  have hcard : Nat.card {K : Face X // K.rank = 4} = {K : Face X | K.rank = 4}.ncard :=
    Nat.card_coe_set_eq {K : Face X | K.rank = 4}
  have hPN : Nat.card {G : Face X //
      G.rank = 4 ∧ G ≠ R ∧ ∃ C : Face X, C.rank = 3 ∧ C ≤ R ∧ C ≤ G} = PN.ncard :=
    Nat.card_coe_set_eq PN
  have hRM : Nat.card {G : Face X //
      G.rank = 4 ∧ G ≠ R ∧ ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G} = RM.ncard :=
    Nat.card_coe_set_eq RM
  rw [hcard, hall, ncard_insert_of_notMem hRnot, ncard_union_eq hdisj, hPN, hRM]

/-- **(f)**: `e - u - 1 = t - |U|` in `ℤ`, where `e` is the facet surplus, `u`
the charge, `t` the number of remote facets and `U` the set of vertices of `R` adjacent to both
exterior vertices. -/
theorem facetSurplus_sub_charge_two_exterior (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) :
    facetSurplus X - charge X - 1 = (Nat.card {G : Face X // G.rank = 4 ∧ G ≠ R ∧
      ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G} : ℤ) -
        {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}.ncard := by
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have he := hRpoly.euler_three (R.finrank_vectorSpan_of_rank_eq_add_one hR)
  rw [hRpoly.natCard_rank_eq_one] at he
  have h1 := natCard_edges_two_exterior hX h4 hR hxy hext
  have h3 := natCard_facets_two_exterior hX h4 hR hxy hext
  have h0 := ncard_extremePoints_two_exterior hX hxy hext
  unfold facetSurplus charge
  rw [h1, h3, h0]
  push_cast
  linarith

/-! ### (h): a prism facet -/

/-- **(h)**: if the facet `R` has the type of the triangular prism
`Δ₂ × Δ₁`, then `f_0(X) = 8`, `u = |U|` and `e = t + 1`. -/
theorem counts_of_prism_two_exterior (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {x y : E} (hxy : x ≠ y)
    (hext : extremePoints ℝ X \ (R : Set E) = {x, y})
    (hP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1)) :
    (extremePoints ℝ X).ncard = 8 ∧
      charge X = {a ∈ extremePoints ℝ (R : Set E) | IsEdge X x a ∧ IsEdge X y a}.ncard ∧
      facetSurplus X = Nat.card {G : Face X // G.rank = 4 ∧ G ≠ R ∧
        ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G} + 1 := by
  obtain ⟨-, h0, h1, h2, -⟩ := hP.prism_faces (R.isFaceOf.polytopeSet hX)
  have h0 : (extremePoints ℝ (R : Set E)).ncard = 6 := h0
  have h1 : Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 := h1
  have h2 : Nat.card {K : Face (R : Set E) // K.rank = 3} = 5 := h2
  have hv := ncard_extremePoints_two_exterior hX hxy hext
  have he := natCard_edges_two_exterior hX h4 hR hxy hext
  have hf := natCard_facets_two_exterior hX h4 hR hxy hext
  refine ⟨by omega, ?_, ?_⟩
  · unfold charge
    rw [he, hv, h0, h1]
    push_cast
    ring
  · unfold facetSurplus
    rw [hf, h2]
    push_cast
    ring

end PolytopeSet

end KalaiD5
