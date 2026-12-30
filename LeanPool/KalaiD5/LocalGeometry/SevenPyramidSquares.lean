/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SevenVertexMoments

/-!
# Squares and base of a seven-vertex pyramid

Let `Y` be a four-dimensional pyramid over `R` with apex `a` and seven vertices.
* (a) `IsPyramid.ncard_facet_le_five_of_seven`: if no `2`-face of `Y` is a pentagon, every facet
  `K ≠ R` has at most five vertices (it is the pyramid over a `2`-face of `R`).
* (b) `IsPyramid.subset_and_exists_lateral_of_square`: a square `S` of `Y` lies in `R`, and
  `L = conv (S ∪ {a})` is a facet of `Y` containing `S` with `V(L) = V(S) ∪ {a}`.
* (c) `IsPyramid.natCard_squares_base_of_seven`: if no `2`-face is a pentagon, `R` has exactly
  `4 - u` squares, from `f₁(R) + Σ_C (f₀(C) - 3) = 3 f₀(R) - 6 = 12` and `f₁(R) = u + 8`.
* (d) `IsPyramid.ncard_twoFace_ne_five_of_charge_eq_one`: if `u = 1`, no `2`-face is a pentagon.

All counts are of geometric faces; the comparison in (c) is in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace IsPyramid

variable {Y R : Set E} {a : E}

/-! ### Helpers on the faces of a pyramid -/

/-- A pyramid has one vertex more than its base (the pyramid faces lemma (a)). -/
private theorem ncard_vertices_eq_base_add_one (h : IsPyramid Y R a) :
    (extremePoints ℝ Y).ncard = (extremePoints ℝ R).ncard + 1 := by
  rw [h.extremePoints_eq, Set.ncard_insert_of_notMem
    (fun hx ↦ h.notMem_affineSpan (subset_affineSpan ℝ R (extremePoints_subset hx)))
    h.polytopeSet.extremePoints_finite]

/-- A face of a pyramid through the apex meets the base in a face of rank one less. -/
private theorem exists_face_inter (h : IsPyramid Y R a) {K : Face Y} (ha : a ∈ (K : Set E)) :
    ∃ C : Face R, (C : Set E) = (K : Set E) ∩ R ∧ K.rank = C.rank + 1 := by
  obtain ⟨e, he⟩ := h.exists_orderIso
  obtain ⟨hc, hb, hr⟩ := he K
  exact ⟨(e K).1, hc, by simpa [hb.2 ha] using hr⟩

/-- A face of a pyramid through the apex is the pyramid over its intersection with the base. -/
private theorem isPyramid_face_inter (h : IsPyramid Y R a) {K : Face Y} (ha : a ∈ (K : Set E)) :
    IsPyramid (K : Set E) ((K : Set E) ∩ R) a where
  polytopeSet :=
    ((K.isFaceOf.inter h.isFaceOf).of_subset h.isFaceOf inter_subset_right).polytopeSet
      h.polytopeSet
  notMem_affineSpan := fun h' ↦ h.notMem_affineSpan (affineSpan_mono ℝ inter_subset_right h')
  eq_convexHull := h.eq_convexHull_insert_inter K.isFaceOf ha

/-- A facet of a four-dimensional pyramid other than the base contains the apex. -/
private theorem apex_mem_of_facet_ne_base (h : IsPyramid Y R a)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) {K : Face Y} (hK : K.rank = 4) (hKR : (K : Set E) ≠ R) :
    a ∈ (K : Set E) := by
  by_contra ha
  exact hKR (h.eq_of_rank_eq_of_notMem K (by rw [hK, h4]) ha)

/-- A `2`-face of a pyramid through the apex has at most three vertices: it meets the base in an
edge, with two vertices. -/
private theorem ncard_extremePoints_le_three_of_apex_mem (h : IsPyramid Y R a) {C : Face Y}
    (hC : C.rank = 3) (ha : a ∈ (C : Set E)) : (extremePoints ℝ (C : Set E)).ncard ≤ 3 := by
  obtain ⟨D, hD, hr⟩ := h.exists_face_inter ha
  have h2 := Face.ncard_extremePoints_le_two h.polytopeSet D (by omega)
  have := (h.isPyramid_face_inter ha).ncard_vertices_eq_base_add_one
  rw [← hD] at this
  omega

/-- The base of a seven-vertex four-dimensional pyramid is a three-polytope with six vertices. -/
private theorem finrank_base_of_seven (h : IsPyramid Y R a)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (h7 : (extremePoints ℝ Y).ncard = 7) :
    (extremePoints ℝ R).ncard = 6 ∧ R.Nonempty ∧ finrank ℝ (vectorSpan ℝ R) = 3 := by
  have h6 : (extremePoints ℝ R).ncard = 6 := by
    have := h.ncard_vertices_eq_base_add_one
    omega
  have hR : R.Nonempty :=
    (Set.nonempty_of_ncard_ne_zero (s := extremePoints ℝ R) (by omega)).mono extremePoints_subset
  have := h.finrank_vectorSpan hR
  exact ⟨h6, hR, by omega⟩

/-! ### Seven pyramid squares -/

/-- **Part (a)**: if no `2`-face of a seven-vertex four-dimensional pyramid
`Y` over `R` is a pentagon, every facet `K ≠ R` has at most five vertices. By
the seven vertex moments lemma (e), `K = conv (C ∪ {a})` for a `2`-face `C` of `R`, with
`f₀(K) = f₀(C) + 1`; `C` is a `2`-face of `Y`, `f₀(C) ≤ 5` as `f₀(K) < 7`, and `f₀(C) ≠ 5`. -/
theorem ncard_facet_le_five_of_seven (h : IsPyramid Y R a)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (h7 : (extremePoints ℝ Y).ncard = 7)
    (h5 : ∀ C : Face Y, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≠ 5)
    {K : Face Y} (hK : K.rank = 4) (hKR : (K : Set E) ≠ R) :
    (extremePoints ℝ (K : Set E)).ncard ≤ 5 := by
  have ha := h.apex_mem_of_facet_ne_base h4 hK hKR
  obtain ⟨C, hCK, hCr⟩ := h.exists_face_inter ha
  have hKC := (h.isPyramid_face_inter ha).ncard_vertices_eq_base_add_one
  rw [← hCK] at hKC
  have hlt := h.polytopeSet_self.ncard_extremePoints_facet_lt h4 hK
  let C' : Face Y := ⟨C, C.isFaceOf.trans h.isFaceOf⟩
  have hC' : C'.rank = 3 := (Face.rank_eq_of_coe_eq (L := C) rfl).trans (by omega)
  have := h5 C' hC'
  change (extremePoints ℝ (C : Set E)).ncard ≠ 5 at this
  omega

/-- **Part (b)**: a square `S` of a seven-vertex four-dimensional pyramid
lies in the base `R`, and `L = conv (S ∪ {a})` is a facet containing `S` with
`V(L) = V(S) ∪ {a}`. A `2`-face through the apex has at most three vertices, so `a ∉ S` and
`S ⊆ R`; then `L` is the pyramid over `S`. -/
theorem subset_and_exists_lateral_of_square (h : IsPyramid Y R a)
    (_h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (_h7 : (extremePoints ℝ Y).ncard = 7)
    {S : Face Y} (hS : S.rank = 3) (hS4 : (extremePoints ℝ (S : Set E)).ncard = 4) :
    (S : Set E) ⊆ R ∧ ∃ L : Face Y, L.rank = 4 ∧ S ≤ L ∧
      extremePoints ℝ (L : Set E) = insert a (extremePoints ℝ (S : Set E)) := by
  have hSR : (S : Set E) ⊆ R := h.subset_of_notMem S.isFaceOf fun ha ↦ by
    have := h.ncard_extremePoints_le_three_of_apex_mem hS ha
    omega
  refine ⟨hSR, ?_⟩
  have hSf : IsFaceOf (S : Set E) R := S.isFaceOf.of_subset h.isFaceOf hSR
  have hSP : PolytopeSet (S : Set E) := S.isFaceOf.polytopeSet h.polytopeSet_self
  have hna : a ∉ affineSpan ℝ (S : Set E) := fun h' ↦
    h.notMem_affineSpan (affineSpan_mono ℝ hSR h')
  let L : Face Y := ⟨convexHull ℝ (insert a (S : Set E)), h.isFaceOf_convexHull_insert hSf⟩
  have hpyr : IsPyramid (L : Set E) (S : Set E) a := ⟨hSP, hna, rfl⟩
  have hSne : (S : Set E).Nonempty := S.nonempty_of_rank_eq_add_one (k := 2) hS
  have hLne : (L : Set E).Nonempty := ⟨a, subset_convexHull ℝ _ (mem_insert a _)⟩
  have hL4 : L.rank = 4 := by
    have h1 := Face.rank_eq_finrank_vectorSpan_add_one L hLne
    have h2 := hpyr.finrank_vectorSpan hSne
    have h3 := S.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hS
    omega
  exact ⟨L, hL4, fun x hx ↦ subset_convexHull ℝ _ (mem_insert_of_mem a hx), hpyr.extremePoints_eq⟩

/-- **Part (c)**: if no `2`-face of a seven-vertex four-dimensional pyramid
`Y` is a pentagon, the base `R` has `4 - u` squares. Its `2`-faces are triangles or squares, so
`Σ_C (f₀(C) - 3)` counts the squares, and
`f₁(R) + Σ_C (f₀(C) - 3) = 3 f₀(R) - 6 = 12` with `f₁(R) = u + 8`
(`IsPyramid.charge_add_eight_eq_of_seven`). -/
theorem natCard_squares_base_of_seven (h : IsPyramid Y R a)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (h7 : (extremePoints ℝ Y).ncard = 7)
    (h5 : ∀ C : Face Y, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≠ 5) :
    (Nat.card {C : Face R // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} : ℤ) +
      charge Y = 4 := by
  classical
  obtain ⟨h6, hR, hR3⟩ := h.finrank_base_of_seven h4 h7
  have hRP := h.polytopeSet
  have hE := hRP.edges_add_finsum_excess_twoFaces hR3
  have h8 := h.charge_add_eight_eq_of_seven h7
  let T : Face R := ⟨R, IsFaceOf.self hRP.convex⟩
  have hT : T.rank = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one T hR
    have h' : finrank ℝ (vectorSpan ℝ (T : Set E)) = 3 := hR3
    omega
  -- every `2`-face of `R` has three or four vertices
  have hterm : ∀ C : {C : Face R // C.rank = 3},
      (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) =
        if (extremePoints ℝ (C : Set E)).ncard = 4 then 1 else 0 := fun C ↦ by
    have hCP : PolytopeSet (C.val : Set E) := C.val.isFaceOf.polytopeSet hRP
    have h2 : finrank ℝ (vectorSpan ℝ (C.val : Set E)) = 2 :=
      C.val.finrank_vectorSpan_of_rank_eq_add_one (k := 2) C.property
    have hlow := hCP.finrank_vectorSpan_add_one_le_ncard
      (C.val.nonempty_of_rank_eq_add_one (k := 2) C.property)
    rw [h2] at hlow
    have hlt : C.val < T :=
      (show C.val ≤ T from C.val.isFaceOf.isExtreme.subset).lt_of_ne fun he ↦ by
        have := C.property
        rw [he, hT] at this
        omega
    have hup := ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hRP hlt)
      hRP.extremePoints_finite
    change (extremePoints ℝ (C.val : Set E)).ncard < (extremePoints ℝ R).ncard at hup
    have hC' : (⟨C.val, C.val.isFaceOf.trans h.isFaceOf⟩ : Face Y).rank = 3 :=
      (Face.rank_eq_of_coe_eq (L := C.val) rfl).trans C.property
    have h5C := h5 _ hC'
    change (extremePoints ℝ (C.val : Set E)).ncard ≠ 5 at h5C
    split_ifs with h4' <;> omega
  have hsum : ∑ᶠ C : {C : Face R // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) =
      Nat.card {C : Face R // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} := by
    have := hRP.finite_face
    have : Fintype {C : Face R // C.rank = 3} := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun C _ ↦ hterm C, Finset.sum_boole,
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun C : Face R ↦ C.rank = 3) fun C ↦ (extremePoints ℝ (C : Set E)).ncard = 4).symm,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum, h6] at hE
  omega

/-- **Part (d)**: if `u = 1`, no `2`-face of a seven-vertex four-dimensional
pyramid `Y` is a pentagon. A pentagon through the apex would have three vertices; otherwise it is a
facet of `R` with `f₀ = 5 = f₀(R) - 1`, so `R` is a pyramid over it
(`exists_isPyramid_of_ncard_add_one`) and `f₁(R) = 10`, whereas `f₁(R) = u + 8 = 9`. -/
theorem ncard_twoFace_ne_five_of_charge_eq_one (h : IsPyramid Y R a)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (h7 : (extremePoints ℝ Y).ncard = 7)
    (hu : charge Y = 1) {C : Face Y} (hC : C.rank = 3) :
    (extremePoints ℝ (C : Set E)).ncard ≠ 5 := by
  intro hC5
  obtain ⟨h6, hR, hR3⟩ := h.finrank_base_of_seven h4 h7
  by_cases ha : a ∈ (C : Set E)
  · have := h.ncard_extremePoints_le_three_of_apex_mem hC ha
    omega
  have hCR : (C : Set E) ⊆ R := h.subset_of_notMem C.isFaceOf ha
  let D : Face R := ⟨C, C.isFaceOf.of_subset h.isFaceOf hCR⟩
  have hD : D.rank = 3 := (Face.rank_eq_of_coe_eq (L := C) rfl).trans hC
  have hC5' : (extremePoints ℝ (D : Set E)).ncard = 5 := hC5
  obtain ⟨b, -, hbC, R', hR'⟩ :=
    h.polytopeSet.exists_isPyramid_of_ncard_add_one (G := D) (by rw [hD, hR3])
      (by rw [hC5', h6])
  have hDR' := hR'.eq_of_rank_eq_of_notMem D (by rw [hD, hR3]) hbC
  subst hDR'
  have h1 := hR'.natCard_edges
  have hDP : PolytopeSet (D : Set E) := D.isFaceOf.polytopeSet h.polytopeSet
  have h2 := hDP.natCard_polygon_edges (D.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hD)
  have h3 := h.charge_add_eight_eq_of_seven h7
  omega

end IsPyramid

end KalaiD5
