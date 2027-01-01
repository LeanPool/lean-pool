/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.LocalGeometry.Packing
public import LeanPool.KalaiD5.LocalGeometry.RidgeSquareSmall

/-!
# Moments of the facets of a seven-vertex four-polytope; the edges at the apex of a pyramid

For a facet `K` of a polytope `Y` of dimension `4`, the moment `θ(K) = f₂(K) - f₀(K)` is
expressed by
comparing `Nat.card {C : Face K // C.rank = 3}` with `(extremePoints ℝ K).ncard`, so no subtraction
occurs.
* (a) `PolytopeSet.five_le_ncard_of_ncard_lt_natCard_twoFaces`: a three-polytope with `θ > 0` has at
  least five vertices, as `0 ≤ Δ₂ = 2 (f₀ - 4) - (f₂ - 4)` (`twoFaceExcess_eq_of_finrank_eq_three`).
* (b) `PolytopeSet.natCard_twoFaces_le_ncard_of_charge_eq_one`: if `u = 1` and `v ≤ 3`, every facet
  has `θ ≤ 0`, and `θ = 0` only with at most five vertices.
* (c) `IsPyramid.natCard_twoFaces_eq_ncard_of_charge_eq_two`: a seven-vertex pyramid with `u = 2`
  has `θ = 0` at every facet.
* (d) `PolytopeSet.natCard_bipyramids_eq_two_of_seven`: a seven-vertex non-pyramid with `e = 2` has
  `u = 3`, `g = 0` and exactly two triangular-bipyramid facets.
* (e) `IsPyramid.natCard_twoFaces_base_of_seven`, `IsPyramid.natCard_twoFaces_eq_ncard_of_ne_base`:
  a seven-vertex pyramid over `R` has `f₀(R) = 6`, `f₂(R) = e + 4`, `e = u` and `g = 0`; every facet
  `K ≠ R` is the pyramid over the polygon `K ∩ R`, with `θ(K) = 0`.
* the pyramid apex edges lemma: `IsPyramid.natCard_edges_apex` (the apex lies in `f₀(R)` edges) and
  `IsPyramid.natCard_edges` (`f₁(Y) = f₁(R) + f₀(R)`), with no dimension hypothesis.

All counts are of geometric faces; surpluses are compared in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

-- `η[Y]`: the triangular-bipyramid facets of `Y` (five vertices, six `2`-faces), as in
-- `RidgeSquareSmall.lean`.
local notation "η[" Y "]" => (Nat.card {K : Face Y // Face.rank K = 4 ∧
  Set.ncard (extremePoints ℝ (SetLike.coe K)) = 5 ∧
    Nat.card {C : Face (SetLike.coe K) // Face.rank C = 3} = 6} : ℤ)

namespace IsPyramid

variable {Y R : Set E} {a : E}

/-! ### Pyramid apex edges -/

/-- The apex of a pyramid is not in its base. -/
private theorem apex_notMem_base (h : IsPyramid Y R a) : a ∉ R := fun haR ↦
  h.notMem_affineSpan (subset_affineSpan ℝ R haR)

/-- A pyramid has one vertex more than its base (the pyramid faces lemma (a)). -/
private theorem ncard_extremePoints_eq_base_add_one (h : IsPyramid Y R a) :
    (extremePoints ℝ Y).ncard = (extremePoints ℝ R).ncard + 1 := by
  rw [h.extremePoints_eq, Set.ncard_insert_of_notMem
    (fun hx ↦ h.apex_notMem_base (extremePoints_subset hx)) h.polytopeSet.extremePoints_finite]

/-- The faces of rank `k + 1` of a pyramid through the apex correspond to the faces of rank `k` of
the base, by `G ↦ G ∩ R` (the pyramid faces lemma (b)). -/
private theorem natCard_rank_succ_apex (h : IsPyramid Y R a) (k : ℕ) :
    Nat.card {G : Face Y // G.rank = k + 1 ∧ a ∈ (G : Set E)} =
      Nat.card {K : Face R // K.rank = k} := by
  obtain ⟨e, he⟩ := h.exists_orderIso
  rw [Nat.card_congr (e.toEquiv.subtypeEquiv
    (q := fun p : Face R × Bool ↦ p.1.rank = k ∧ p.2 = true) fun G ↦ ?_)]
  · exact Nat.card_congr
      { toFun := fun p ↦ ⟨p.val.1, p.property.1⟩
        invFun := fun K ↦ ⟨(K.val, true), K.property, rfl⟩
        left_inv := by
          rintro ⟨⟨K, b⟩, hK, hb⟩
          obtain rfl : b = true := hb
          rfl
        right_inv := fun K ↦ rfl }
  · obtain ⟨-, hb, hr⟩ := he G
    change G.rank = k + 1 ∧ a ∈ (G : Set E) ↔ (e G).1.rank = k ∧ (e G).2 = true
    rw [hr, ← hb]
    rcases Bool.eq_false_or_eq_true (e G).2 with hb' | hb' <;> simp [hb']

/-- The faces of rank `k + 1` of a pyramid are the faces of rank `k + 1` of the base and the
pyramids over its faces of rank `k` (the pyramid faces lemma (b), the rank formula). -/
private theorem natCard_rank_succ_eq (h : IsPyramid Y R a) (k : ℕ) :
    Nat.card {G : Face Y // G.rank = k + 1} =
      Nat.card {K : Face R // K.rank = k + 1} + Nat.card {K : Face R // K.rank = k} := by
  classical
  have := h.polytopeSet.finite_face
  have := Fintype.ofFinite (Face R)
  obtain ⟨e, he⟩ := h.exists_orderIso
  have hX : Finite (Face Y) := h.polytopeSet_self.finite_face
  have := Fintype.ofFinite (Face Y)
  rw [Nat.card_congr (e.toEquiv.subtypeEquiv
    (q := fun p : Face R × Bool ↦ p.1.rank + (if p.2 then 1 else 0) = k + 1)
    fun G ↦ by rw [(he G).2.2]; rfl),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_zero, add_left_inj]
  rw [Finset.sum_add_distrib, add_comm]

/-- **The apex**: the edges of a pyramid through the apex `a` are the
segments `conv {w, a}` over the vertices `w` of the base, so `a` lies in exactly `f₀(R)` edges. -/
theorem natCard_edges_apex (h : IsPyramid Y R a) :
    Nat.card {K : Face Y // K.rank = 2 ∧ a ∈ (K : Set E)} = (extremePoints ℝ R).ncard :=
  (h.natCard_rank_succ_apex 1).trans h.polytopeSet.natCard_rank_eq_one

/-- **The edge count**: `f₁(Y) = f₁(R) + f₀(R)` for a pyramid `Y` over
`R`; the edges of `Y` are those of `R` and the segments from the apex to the vertices of `R`. -/
theorem natCard_edges (h : IsPyramid Y R a) :
    Nat.card {K : Face Y // K.rank = 2} =
      Nat.card {K : Face R // K.rank = 2} + (extremePoints ℝ R).ncard := by
  rw [← h.polytopeSet.natCard_rank_eq_one]
  exact h.natCard_rank_succ_eq 1

/-! ### Part (e) -/

/-- A face of a pyramid through the apex meets the base in a face of rank one less. -/
private theorem exists_face_base (h : IsPyramid Y R a) {K : Face Y} (ha : a ∈ (K : Set E)) :
    ∃ C : Face R, (C : Set E) = (K : Set E) ∩ R ∧ K.rank = C.rank + 1 := by
  obtain ⟨e, he⟩ := h.exists_orderIso
  obtain ⟨hc, hb, hr⟩ := he K
  exact ⟨(e K).1, hc, by simpa [hb.2 ha] using hr⟩

/-- A face of a pyramid through the apex is the pyramid over its intersection with the base, with
the same apex. -/
private theorem isPyramid_inter (h : IsPyramid Y R a) {K : Face Y} (ha : a ∈ (K : Set E)) :
    IsPyramid (K : Set E) ((K : Set E) ∩ R) a where
  polytopeSet :=
    ((K.isFaceOf.inter h.isFaceOf).of_subset h.isFaceOf inter_subset_right).polytopeSet
      h.polytopeSet
  notMem_affineSpan := fun h' ↦ h.notMem_affineSpan (affineSpan_mono ℝ inter_subset_right h')
  eq_convexHull := h.eq_convexHull_insert_inter K.isFaceOf ha

/-- A three-dimensional pyramid over a polygon has as many `2`-faces as vertices: its `2`-faces are
the base and the triangles over the edges of the base, and a polygon has as many edges as
vertices. -/
private theorem natCard_rank_three_eq_ncard (h : IsPyramid Y R a)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (hR : R.Nonempty) :
    Nat.card {C : Face Y // C.rank = 3} = (extremePoints ℝ Y).ncard := by
  have hR2 : finrank ℝ (vectorSpan ℝ R) = 2 := by
    have := h.finrank_vectorSpan hR
    omega
  have hf := h.natCard_facets hR
  rw [h3, hR2, h.polytopeSet.natCard_polygon_edges hR2] at hf
  rw [hf, h.ncard_extremePoints_eq_base_add_one]

/-- A facet of a four-dimensional pyramid other than the base contains the apex. -/
private theorem apex_mem_of_ne_base (h : IsPyramid Y R a) (h4 : finrank ℝ (vectorSpan ℝ Y) = 4)
    {K : Face Y} (hK : K.rank = 4) (hKR : (K : Set E) ≠ R) : a ∈ (K : Set E) := by
  by_contra ha
  exact hKR (h.eq_of_rank_eq_of_notMem K (by rw [hK, h4]) ha)

/-- **Part (e), the lateral facets**: a facet `K ≠ R` of a four-dimensional
pyramid over `R` with apex `a` is the pyramid over the polygon `K ∩ R`, so `θ(K) = 0`:
`f₂(K) = f₁(K ∩ R) + 1 = f₀(K ∩ R) + 1 = f₀(K)`. -/
theorem natCard_twoFaces_eq_ncard_of_ne_base
    (h : IsPyramid Y R a) (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) {K : Face Y} (hK : K.rank = 4)
    (hKR : (K : Set E) ≠ R) :
    Nat.card {C : Face (K : Set E) // C.rank = 3} = (extremePoints ℝ (K : Set E)).ncard := by
  have ha := h.apex_mem_of_ne_base h4 hK hKR
  obtain ⟨C, hCK, hCr⟩ := h.exists_face_base ha
  have hne : ((K : Set E) ∩ R).Nonempty := hCK ▸ C.nonempty_of_rank_eq_add_one (k := 2) (by omega)
  exact (h.isPyramid_inter ha).natCard_rank_three_eq_ncard
    (K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK) hne

/-- **Part (e), the base**: a four-dimensional pyramid over `R` with seven
vertices has `f₀(R) = 6`, `f₂(R) = e + 4` (its facets are `R` and the pyramids over the `2`-faces of
`R`), `e = u` and `g = 0` (`IsPyramid.charge_eq_facetSurplus`, `IsPyramid.toricG2_eq_zero`). -/
theorem natCard_twoFaces_base_of_seven (h : IsPyramid Y R a)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (h7 : (extremePoints ℝ Y).ncard = 7) :
    (extremePoints ℝ R).ncard = 6 ∧
      (Nat.card {C : Face R // C.rank = 3} : ℤ) = facetSurplus Y + 4 ∧
      facetSurplus Y = charge Y ∧ toricG2 Y = 0 := by
  have h6 : (extremePoints ℝ R).ncard = 6 := by
    have := h.ncard_extremePoints_eq_base_add_one
    omega
  have hR : R.Nonempty :=
    (Set.nonempty_of_ncard_ne_zero (s := extremePoints ℝ R) (by omega)).mono extremePoints_subset
  have h3 : finrank ℝ (vectorSpan ℝ R) = 3 := by
    have := h.finrank_vectorSpan hR
    omega
  have hf := h.natCard_facets hR
  rw [h4, h3] at hf
  refine ⟨h6, ?_, (h.charge_eq_facetSurplus h4).symm, h.toricG2_eq_zero h4⟩
  have he : facetSurplus Y = (Nat.card {G : Face Y // G.rank = 4} : ℤ) - 5 := rfl
  rw [he, hf]
  push_cast
  ring

/-- **Part (c)**: a four-dimensional pyramid with seven vertices and `u = 2`
has `θ(K) = 0` at every facet: `θ(R) = e + 4 - 6 = u - 2 = 0` by (e), and the other facets by
(e). -/
theorem natCard_twoFaces_eq_ncard_of_charge_eq_two
    (h : IsPyramid Y R a) (h4 : finrank ℝ (vectorSpan ℝ Y) = 4)
    (h7 : (extremePoints ℝ Y).ncard = 7) (hu : charge Y = 2) {K : Face Y} (hK : K.rank = 4) :
    Nat.card {C : Face (K : Set E) // C.rank = 3} = (extremePoints ℝ (K : Set E)).ncard := by
  by_cases hKR : (K : Set E) = R
  · obtain ⟨h6, hf, he, -⟩ := h.natCard_twoFaces_base_of_seven h4 h7
    rw [hKR, h6]
    omega
  · exact h.natCard_twoFaces_eq_ncard_of_ne_base h4 hK hKR

/-- Part (b), the pyramid case: in a four-dimensional pyramid with seven
vertices and `u = 1`, the base has `θ(R) = u - 2 < 0`, and every other facet `K = conv (C ∪ {a})`
has `θ(K) = 0` and `f₀(K) = f₀(C) + 1 ≤ 5`. If `f₀(C) = 5 = f₀(R) - 1`, then `R` is the pyramid over
`C` (`exists_isPyramid_of_ncard_add_one`), so `f₁(R) = f₁(C) + f₀(C) = 10`, whereas
`f₁(R) = u + 8 = 9` (`IsPyramid.charge_add_eight_eq_of_seven`). -/
private theorem natCard_twoFaces_le_ncard_of_seven_of_charge_eq_one (h : IsPyramid Y R a)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (h7 : (extremePoints ℝ Y).ncard = 7)
    (hu : charge Y = 1) {K : Face Y} (hK : K.rank = 4) :
    Nat.card {C : Face (K : Set E) // C.rank = 3} ≤ (extremePoints ℝ (K : Set E)).ncard ∧
      (Nat.card {C : Face (K : Set E) // C.rank = 3} = (extremePoints ℝ (K : Set E)).ncard →
        (extremePoints ℝ (K : Set E)).ncard ≤ 5) := by
  obtain ⟨h6, hf, he, -⟩ := h.natCard_twoFaces_base_of_seven h4 h7
  by_cases hKR : (K : Set E) = R
  · rw [hKR, h6]
    constructor <;> omega
  refine ⟨(h.natCard_twoFaces_eq_ncard_of_ne_base h4 hK hKR).le, fun _ ↦ ?_⟩
  have ha := h.apex_mem_of_ne_base h4 hK hKR
  obtain ⟨C, hCK, hCr⟩ := h.exists_face_base ha
  have hC3 : C.rank = 3 := by omega
  have hKC := (h.isPyramid_inter ha).ncard_extremePoints_eq_base_add_one
  rw [← hCK] at hKC
  have hlt := h.polytopeSet_self.ncard_extremePoints_facet_lt h4 hK
  by_contra hgt
  have hC5 : (extremePoints ℝ (C : Set E)).ncard + 1 = (extremePoints ℝ R).ncard := by omega
  have hR : R.Nonempty :=
    (Set.nonempty_of_ncard_ne_zero (s := extremePoints ℝ R) (by omega)).mono extremePoints_subset
  have hR3 : finrank ℝ (vectorSpan ℝ R) = 3 := by
    have := h.finrank_vectorSpan hR
    omega
  obtain ⟨b, -, hbC, R', hR'⟩ :=
    h.polytopeSet.exists_isPyramid_of_ncard_add_one (G := C) (by rw [hC3, hR3]) hC5
  have hCR' := hR'.eq_of_rank_eq_of_notMem C (by rw [hC3, hR3]) hbC
  subst hCR'
  have h1 := hR'.natCard_edges
  have hCP : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet h.polytopeSet
  have h2 := hCP.natCard_polygon_edges (C.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hC3)
  have h3 := h.charge_add_eight_eq_of_seven h7
  omega

end IsPyramid

/-! ### Part (a), (b), (d) -/

namespace PolytopeSet

/-- **Part (a)**: a three-polytope `K` with `θ(K) = f₂(K) - f₀(K) > 0` has at
least five vertices. By the ridge moment eight lemma (c), `θ(K) = f₀(K) - 4 - Δ₂(K)`, and `Δ₂(K) ≥
0` since every `2`-face has at least three vertices. -/
theorem five_le_ncard_of_ncard_lt_natCard_twoFaces {K : Set E} (hK : PolytopeSet K)
    (h3 : finrank ℝ (vectorSpan ℝ K) = 3)
    (hθ : (extremePoints ℝ K).ncard < Nat.card {C : Face K // C.rank = 3}) :
    5 ≤ (extremePoints ℝ K).ncard := by
  have h := hK.twoFaceExcess_eq_of_finrank_eq_three h3
  have h0 := hK.twoFaceExcess_nonneg
  omega

/-- A facet `K` of `Y` with at most five vertices has `θ(K) = 0`, or is a triangular bipyramid
(`f₀(K) = 5`, `f₂(K) = 6`): four vertices give a tetrahedron (`natCard_rank_eq_choose`), five give
`f₂ ∈ {5, 6}` (`five_vertex_counts`). -/
private theorem natCard_twoFaces_of_le_five {Y : Set E} (hY : PolytopeSet Y) {K : Face Y}
    (hK : K.rank = 4) (hle : (extremePoints ℝ (K : Set E)).ncard ≤ 5) :
    Nat.card {C : Face (K : Set E) // C.rank = 3} = (extremePoints ℝ (K : Set E)).ncard ∨
      (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6 := by
  have hP : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hY
  have h3 : finrank ℝ (vectorSpan ℝ (K : Set E)) = 3 :=
    K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK
  have hlow := hP.finrank_vectorSpan_add_one_le_ncard (K.nonempty_of_rank_eq_add_one (k := 3) hK)
  rw [h3] at hlow
  by_cases h4 : (extremePoints ℝ (K : Set E)).ncard = 4
  · have h := hP.natCard_rank_eq_choose (by rw [h3, h4]) 3
    rw [h3] at h
    norm_num [Nat.choose] at h
    exact Or.inl (h.trans h4.symm)
  · have h5 : (extremePoints ℝ (K : Set E)).ncard = 5 := by omega
    obtain ⟨hf, -, -⟩ := five_vertex_counts hP h3 h5
    rcases hf with ⟨-, h3'⟩ | ⟨-, h3'⟩
    · exact Or.inl (h3'.trans h5.symm)
    · exact Or.inr ⟨h5, h3'⟩

/-- **Part (b)** (unit facets): if a four-polytope `Y` has `u = 1` and
`v ≤ 3`, then `θ(K) ≤ 0` at every facet `K`, and `θ(K) = 0` only if `f₀(K) ≤ 5`. By
`signature_of_charge_eq_one`, `v ∈ {1, 2}`. At `v = 1` every facet has at most five vertices and
none
is a triangular bipyramid (`natCard_bipyramids_eq_zero_of_charge_eq_one`), so `θ = 0`. At `v = 2`,
`Y` is a pyramid, as otherwise `u ≥ 3` (`three_le_charge_of_seven`), and (e) applies. -/
theorem natCard_twoFaces_le_ncard_of_charge_eq_one {Y : Set E} (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (hu : charge Y = 1) (hv : vertexSurplus Y ≤ 3)
    {K : Face Y} (hK : K.rank = 4) :
    Nat.card {C : Face (K : Set E) // C.rank = 3} ≤ (extremePoints ℝ (K : Set E)).ncard ∧
      (Nat.card {C : Face (K : Set E) // C.rank = 3} = (extremePoints ℝ (K : Set E)).ncard →
        (extremePoints ℝ (K : Set E)).ncard ≤ 5) := by
  obtain ⟨-, -, hcases⟩ := signature_of_charge_eq_one hY h4 hu hv
  have hvs : vertexSurplus Y = ((extremePoints ℝ Y).ncard : ℤ) - 5 := rfl
  rcases hcases with ⟨hv1, -⟩ | ⟨hv2, -⟩
  · have hlt := hY.ncard_extremePoints_facet_lt h4 hK
    have h5 : (extremePoints ℝ (K : Set E)).ncard ≤ 5 := by omega
    rcases hY.natCard_twoFaces_of_le_five hK h5 with hθ | ⟨hK5, hK6⟩
    · exact ⟨hθ.le, fun _ ↦ h5⟩
    · exfalso
      have := hY.finite_face
      have hpos' : 0 < Nat.card {K : Face Y // K.rank = 4 ∧
          (extremePoints ℝ (K : Set E)).ncard = 5 ∧
            Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} :=
        Nat.card_pos_iff.2 ⟨⟨⟨K, hK, hK5, hK6⟩⟩, inferInstance⟩
      have hpos : (0 : ℤ) < η[Y] := by exact_mod_cast hpos'
      have := hY.natCard_bipyramids_eq_zero_of_charge_eq_one h4 hu hv
      omega
  · have h7 : (extremePoints ℝ Y).ncard = 7 := by omega
    by_cases hp : ∃ (R : Set E) (a : E), IsPyramid Y R a
    · obtain ⟨R, a, h⟩ := hp
      exact h.natCard_twoFaces_le_ncard_of_seven_of_charge_eq_one h4 h7 hu hK
    · push Not at hp
      have := hY.three_le_charge_of_seven h4 h7 hp
      omega

/-- **Part (d)**: a four-polytope with seven vertices that is not a pyramid,
with `e = 2`, has `u = 3`, `g = 0` and `η = 2`. By the small facet edges lemma (d), `u ≥ 3` and
every facet has at most five vertices; packing (`disjointFacetPairs_add_le_charge`) gives
`2 g + 2 u ≤ e (e + 1) = 6`; and `η = Δ = 2 u - v - e - g = 2`
(`finsum_eq_natCard_bipyramids_of_le_five`, `finsum_natCard_rank_three_sub_ncard_ridges`). -/
theorem natCard_bipyramids_eq_two_of_seven {Y : Set E} (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (h7 : (extremePoints ℝ Y).ncard = 7)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid Y R a) (he : facetSurplus Y = 2) :
    charge Y = 3 ∧ toricG2 Y = 0 ∧ η[Y] = 2 := by
  have hu := hY.three_le_charge_of_seven h4 h7 hnp
  have hp := hY.disjointFacetPairs_add_le_charge h4
  have hg := hY.toricG2_nonneg (by omega)
  have hD : (0 : ℤ) ≤ disjointFacetPairs Y := Int.natCast_nonneg _
  rw [he] at hp
  have hu3 : charge Y = 3 := by omega
  have hg0 : toricG2 Y = 0 := by omega
  refine ⟨hu3, hg0, ?_⟩
  have h5 : ∀ K : Face Y, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 5 := fun K hK ↦
    hY.ncard_extremePoints_facet_le_five_of_seven h4 h7 hnp hK
  have h1 := hY.finsum_eq_natCard_bipyramids_of_le_five h5
  have h2 := hY.finsum_natCard_rank_three_sub_ncard_ridges h4
  have hv : vertexSurplus Y = 2 := by simp [vertexSurplus, h7]
  rw [← h1, h2, hu3, hv, he, hg0]
  norm_num

end PolytopeSet

end KalaiD5
