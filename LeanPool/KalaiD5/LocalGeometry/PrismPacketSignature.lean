/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.LocalGeometry.PrismPacketNine
public import LeanPool.KalaiD5.LocalGeometry.PrismPacketStacking
public import LeanPool.KalaiD5.LocalGeometry.VertexCharge
public import LeanPool.KalaiD5.Recognition.StackedPrism.Counts

/-!
# The signature of a four-polytope with a full prism packet

Let `X` be a polytope of dimension `4` with at most nine vertices and charge `u ≤ 3`, and `R` a
facet of the type of the prism `Δ₂ × Δ₁` whose three squares `Q` lie in facets `G_Q ≠ R` with five
vertices (`hpack`, the five-vertex form of a full prism packet). The signature is
`(v, u, z, e, g)` with `v = vertexSurplus`, `u = charge`, `z = flagDefect`, `e = facetSurplus` and
`g = toricG2`.
* `f₀(X) ∈ {7, 8}`: `ncard_extremePoints_eq_seven_or_eight_of_prismPacket` (Steps 1-4,
  `PrismPacketNine.lean`).
* `f₀ = 7`: `R` is a facet with `f₀ - 1` vertices, so `X` is a pyramid
  (`exists_isPyramid_of_ncard_add_one`), with `u = e`, `z = 2 e - v` and `g = 0`
  (`IsPyramid.charge_eq_facetSurplus`, `IsPyramid.flagDefect_eq`, `IsPyramid.toricG2_eq_zero`).
* `f₀ = 8`: `X` is obtained by stacking a vertex on a facet of a polytope of type
  `L = pyr¹ (Δ₂ × Δ₁)` (`exists_isStacking_of_prismPacket`), so `f₁ = 19` and `f₂ = 20`
  (`natCard_rank_two_of_stackedPrism`, `natCard_rank_three_of_stackedPrism`, through
  `IsStacking.natCard_rank_eq`), and `f₃ = 9` by Euler's relation: `(v, u, e) = (3, 3, 4)`.
* The ridge moments (`ridge_of_prismPacket`): with `a_K = f₀(K) - 4` and `b_K = f₂(K) - 4` over the
  facets `K`, `∑ a_K = 4 v - 4 e + u + z` and `∑ b_K = 2 v - 2 e + 2 u`
  (`finsum_ncard_extremePoints_ridges`, `finsum_natCard_rank_three_ridges`), and
  `0 ≤ a_K ≤ 2 b_K` (`ridgeMoment_nonneg_of_finrank_eq_three`). The prism `R` and its three mates
  are four distinct facets (`G_Q ∩ R = Q`) with `a ≥ 1`, hence `b ≥ 1`. In both cases
  `∑ b_K = 4`, so every other facet has `b_K = 0`, hence `a_K = 0`: it has four vertices, which is
  (d), and `∑ a_K = 2 + 3 · 1 = 5`. At `f₀ = 7` this gives `e = 1`, so the signature
  `(2, 1, 0, 1, 0)`; at `f₀ = 8` it gives `z = 6` and `g = v - 3 e + z + u = 0`
  (`toricG2_eq_of_finrank_eq_four`), the signature `(3, 3, 6, 4, 0)`.

Route notes. At `f₀ = 7` one could read `e = 1` off `IsPyramid.natCard_facets`; the base of the
pyramid given by `exists_isPyramid_of_ncard_add_one` is not identified with `R` there, so `e` comes
from the ridge moments instead. At `f₀ = 8` the counts `f₁ = 19` and `f₃ = 9` are read off the
stacking through the face numbers of `F₁`. The ridge argument uses
`b_K ≥ a_K / 2` for the packet facets instead of computing their `2`-faces.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- Part (b), (c), the counts: at seven vertices `X` is a pyramid, with `v = 2`,
`u = e`, `z = 2 e - v` and `g = 0`; at eight vertices `(v, u, e) = (3, 3, 4)`. -/
private theorem counts_of_prismPacket (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard ≤ 9)
    (hu : charge X ≤ 3) {R : Face X} (hR : R.rank = 4)
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hpack : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5) :
    (vertexSurplus X = 2 ∧ charge X = facetSurplus X ∧
        flagDefect X = 2 * facetSurplus X - vertexSurplus X ∧ toricG2 X = 0) ∨
      (vertexSurplus X = 3 ∧ charge X = 3 ∧ facetSurplus X = 4) := by
  rcases hX.ncard_extremePoints_eq_seven_or_eight_of_prismPacket h4 h9 hu hR hRP hpack with
    h7 | h8
  · -- `f₀ = 7`: `X` is a pyramid
    have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
    obtain ⟨-, hR6, -⟩ := hRP.prism_faces hRpoly
    obtain ⟨a, -, -, B, hB⟩ :=
      hX.exists_isPyramid_of_ncard_add_one (G := R) (by rw [hR, h4]) (by omega)
    exact Or.inl ⟨by rw [vertexSurplus, h7]; norm_num, hB.charge_eq_facetSurplus h4,
      hB.flagDefect_eq h4, hB.toricG2_eq_zero h4⟩
  · -- `f₀ = 8`: `X` is a realization of `F₁`
    have hT := hX.exists_isStacking_of_prismPacket h4 h8 hu hR hRP hpack
    have h2 := natCard_rank_two_of_stackedPrism (h := 1) (by norm_num) hT
    have h3 := natCard_rank_three_of_stackedPrism (h := 1) (by norm_num) hT
    have he := hX.euler_four h4
    have hv : (Nat.card {K : Face X // K.rank = 1} : ℤ) = 8 := by
      rw [hX.natCard_rank_eq_one, h8]
      norm_num
    norm_num at h2 h3
    refine Or.inr ⟨by rw [vertexSurplus, h8]; norm_num, ?_, ?_⟩
    · rw [charge, h8, h2]
      norm_num
    · rw [facetSurplus]
      linarith

/-- **The ridge moments of a full prism packet** (the low charge packet theorem (d), and `z` in (b),
(c)). If `∑_K (f₂(K) - 4) = 2 v - 2 e + 2 u ≤ 4` over the facets `K`, then every facet with at
least five
vertices is `R` or contains a square of `R`, and `∑_K (f₀(K) - 4) = 4 v - 4 e + u + z = 5`. -/
private theorem ridge_of_prismPacket (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4)
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hpack : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5)
    (hb : 2 * vertexSurplus X - 2 * facetSurplus X + 2 * charge X ≤ 4) :
    4 * vertexSurplus X - 4 * facetSurplus X + charge X + flagDefect X = 5 ∧
      ∀ K : Face X, K.rank = 4 → 5 ≤ (extremePoints ℝ (K : Set E)).ncard →
        K = R ∨ ∃ Q : Face X, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R ∧
          Q ≤ K := by
  classical
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  obtain ⟨-, hR6, -, -, -, hsq, -⟩ := hRP.prism_faces hRpoly
  have := hX.finite_face
  have := hRpoly.finite_face
  let F := {K : Face X // K.rank = 4}
  let Sq := {C : Face (R : Set E) // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4}
  have := Fintype.ofFinite F
  have := Fintype.ofFinite Sq
  have hCR : ∀ C : Sq, R.ofFace C.val ≤ R := fun C z hz ↦ C.val.isFaceOf.isExtreme.subset hz
  -- the mates of the three squares, four distinct facets with `R`
  choose G hG hQG hGR hG5 using fun C : Sq ↦ hpack (R.ofFace C.val) C.property.1 C.property.2
      (hCR C)
  let m : Sq → F := fun C ↦ ⟨G C, hG C⟩
  have hm : Function.Injective m := by
    intro C C' h
    have h' : G C = G C' := congrArg Subtype.val h
    have e₁ := Face.coe_inter_eq_of_rank_eq_add_one hX (hQG C) (hCR C)
      (by rw [hG C, Face.rank_ofFace, C.property.1]) (by rw [hR, Face.rank_ofFace,
                                                           C.property.1]) (hGR C)
    have e₂ := Face.coe_inter_eq_of_rank_eq_add_one hX (hQG C') (hCR C')
      (by rw [hG C', Face.rank_ofFace, C'.property.1]) (by rw [hR, Face.rank_ofFace,
                                                             C'.property.1]) (hGR C')
    rw [h'] at e₁
    exact Subtype.ext (SetLike.coe_injective (e₁.symm.trans e₂))
  let R' : F := ⟨R, hR⟩
  have hR'm : R' ∉ Finset.image m Finset.univ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun C h ↦ hGR C (congrArg Subtype.val h)
  set P := insert R' (Finset.image m Finset.univ) with hP
  -- `a_K = f₀(K) - 4` and `b_K = f₂(K) - 4`
  let a : F → ℤ := fun K ↦ ((extremePoints ℝ ((K : Face X) : Set E)).ncard : ℤ) - 4
  let b : F → ℤ := fun K ↦ (Nat.card {C : Face ((K : Face X) : Set E) // C.rank = 3} : ℤ) - 4
  have ha0 : ∀ K : F, 0 ≤ a K := fun K ↦ by
    have hKP : PolytopeSet ((K : Face X) : Set E) := K.val.isFaceOf.polytopeSet hX
    have h := hKP.finrank_vectorSpan_add_one_le_ncard (K.val.nonempty_of_rank_eq_add_one (k :=
        3) K.property)
    rw [K.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) K.property] at h
    simp only [a]
    omega
  have hab : ∀ K : F, a K ≤ 2 * b K := fun K ↦ by
    have hKP : PolytopeSet ((K : Face X) : Set E) := K.val.isFaceOf.polytopeSet hX
    have h := hKP.ridgeMoment_nonneg_of_finrank_eq_three
      (K.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) K.property)
    simp only [a, b]
    linarith
  have hsa : ∑ K, a K = 4 * vertexSurplus X - 4 * facetSurplus X + charge X + flagDefect X := by
    rw [← finsum_eq_sum_of_fintype]
    exact hX.finsum_ncard_extremePoints_ridges h4
  have hsb : ∑ K, b K = 2 * vertexSurplus X - 2 * facetSurplus X + 2 * charge X := by
    rw [← finsum_eq_sum_of_fintype]
    exact hX.finsum_natCard_rank_three_ridges h4
  -- the packet: `a = 2` at `R`, `a = 1` at the mates
  have haR : a R' = 2 := by
    simp only [a, R', hR6]
    norm_num
  have ham : ∀ C, a (m C) = 1 := fun C ↦ by
    simp only [a, m, hG5 C]
    norm_num
  have haP : ∀ K ∈ P, 1 ≤ a K := by
    intro K hK
    rw [hP, Finset.mem_insert, Finset.mem_image] at hK
    rcases hK with rfl | ⟨C, -, rfl⟩
    · rw [haR]; norm_num
    · rw [ham C]
  have hcard : P.card = 4 := by
    rw [hP, Finset.card_insert_of_notMem hR'm, Finset.card_image_of_injective _ hm,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hsq]
  have hPb : ((P.card : ℕ) : ℤ) ≤ ∑ K ∈ P, b K := by
    have h := Finset.card_nsmul_le_sum P b 1 fun K hK ↦ by
      have := haP K hK
      have := hab K
      omega
    simpa using h
  -- every other facet has `b = 0`, hence `a = 0`
  have hsplit_b := Finset.sum_sdiff (Finset.subset_univ P) (f := b)
  have hout : ∀ K ∉ P, a K = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ \ P) (f := b)
      fun K _ ↦ by have := ha0 K; have := hab K; omega).1 (by
        have : 0 ≤ ∑ K ∈ Finset.univ \ P, b K :=
          Finset.sum_nonneg fun K _ ↦ by have := ha0 K; have := hab K; omega
        rw [hcard] at hPb
        omega)
    intro K hK
    have := hz K (Finset.mem_sdiff.2 ⟨Finset.mem_univ K, hK⟩)
    have := ha0 K
    have := hab K
    omega
  refine ⟨?_, fun K hK hK5 ↦ ?_⟩
  · have hPa : ∑ K ∈ P, a K = 5 := by
      rw [hP, Finset.sum_insert hR'm, Finset.sum_image fun C _ C' _ h ↦ hm h, haR]
      simp only [ham]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hsq]
      norm_num
    have hsplit_a := Finset.sum_sdiff (Finset.subset_univ P) (f := a)
    rw [Finset.sum_eq_zero fun K hK ↦ hout K (Finset.mem_sdiff.1 hK).2, hPa, hsa] at hsplit_a
    omega
  · have hKP : (⟨K, hK⟩ : F) ∈ P := by
      by_contra hn
      have := hout _ hn
      simp only [a] at this
      omega
    rw [hP, Finset.mem_insert, Finset.mem_image] at hKP
    rcases hKP with h | ⟨C, -, h⟩
    · exact Or.inl (congrArg Subtype.val h)
    · refine Or.inr ⟨R.ofFace C.val, C.property.1, C.property.2, hCR C, ?_⟩
      rw [← show G C = K from congrArg Subtype.val h]
      exact hQG C

/-- **Part (a)-(c), the signature**. Let `X` be a polytope of dimension
`4` with at most nine vertices and charge at most `3`, and `R` a facet of the type of the prism
`Δ₂ × Δ₁` such that every square `Q` of `R` (a face of rank `3` with four vertices) lies in a facet
`G ≠ R` with five vertices (the five-vertex form of a full prism packet).
Then the signature `(v, u, z, e, g)` of `X` is `(2, 1, 0, 1, 0)` (seven vertices, type `L`) or
`(3, 3, 6, 4, 0)` (eight vertices, `C₈`). -/
theorem signature_of_prismPacket (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard ≤ 9)
    (hu : charge X ≤ 3) {R : Face X} (hR : R.rank = 4)
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hpack : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5) :
    (vertexSurplus X = 2 ∧ charge X = 1 ∧ flagDefect X = 0 ∧ facetSurplus X = 1 ∧
        toricG2 X = 0) ∨
      (vertexSurplus X = 3 ∧ charge X = 3 ∧ flagDefect X = 6 ∧ facetSurplus X = 4 ∧
        toricG2 X = 0) := by
  rcases counts_of_prismPacket hX h4 h9 hu hR hRP hpack with ⟨hv, hue, hz, hg⟩ | ⟨hv, hu3, he⟩
  · obtain ⟨hsum, -⟩ := ridge_of_prismPacket hX h4 hR hRP hpack (by rw [hv, hue]; linarith)
    rw [hz, hue, hv] at hsum
    have he : facetSurplus X = 1 := by linarith
    exact Or.inl ⟨hv, by rw [hue, he], by rw [hz, he, hv]; norm_num, he, hg⟩
  · obtain ⟨hsum, -⟩ := ridge_of_prismPacket hX h4 hR hRP hpack
      (by rw [hv, hu3, he]; norm_num)
    rw [hv, hu3, he] at hsum
    have hz : flagDefect X = 6 := by linarith
    refine Or.inr ⟨hv, hu3, hz, he, ?_⟩
    rw [hX.toricG2_eq_of_finrank_eq_four h4, hv, he, hz, hu3]
    norm_num

/-- **Part (d), the facets with at least five vertices**. Under the
hypotheses of `signature_of_prismPacket`, a facet `K` of `X` with at least five vertices is `R` or
contains a square of `R` (it is the mate of that square): every other facet is a tetrahedron. -/
theorem eq_or_exists_square_le_of_prismPacket (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard ≤ 9)
    (hu : charge X ≤ 3) {R : Face X} (hR : R.rank = 4)
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hpack : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5)
    {K : Face X} (hK : K.rank = 4) (hK5 : 5 ≤ (extremePoints ℝ (K : Set E)).ncard) :
    K = R ∨ ∃ Q : Face X, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R ∧
      Q ≤ K := by
  have hb : 2 * vertexSurplus X - 2 * facetSurplus X + 2 * charge X ≤ 4 := by
    rcases counts_of_prismPacket hX h4 h9 hu hR hRP hpack with ⟨hv, hue, -⟩ | ⟨hv, hu3, he⟩
    · rw [hv, hue]
      linarith
    · rw [hv, hu3, he]
      norm_num
  exact (ridge_of_prismPacket hX h4 hR hRP hpack hb).2 K hK hK5

end PolytopeSet

end KalaiD5
