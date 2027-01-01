/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DifferenceMoment
public import LeanPool.KalaiD5.LocalGeometry.ComplementarySquare
public import LeanPool.KalaiD5.LocalGeometry.ComplementaryTetrahedra
public import LeanPool.KalaiD5.LocalGeometry.ComplementaryTriangles
public import LeanPool.KalaiD5.LocalGeometry.SmallFullWeight

/-!
# The ridge price at an eight-vertex facet with `e ≥ 4`

Let `X` be a centrally symmetric five-polytope with centre `0` and at most sixteen facets, and `F`
a nonpyramidal facet of `X` with eight vertices and facet surplus `e ≥ 4`. Write `v`, `e`, `u`,
`g`, `z` for the vertex surplus, facet surplus, charge, toric `g₂` and flag defect of `F`, and
`θ(K) = f₂(K) - f₀(K)` for a facet `K` of `F`. Then `e + 2g ≤ 2u - 3`, strictly if `g > 0`
(`CentralAt.joint_resource_of_four_le_facetSurplus`).

* Step 1. `v = 3` and `r = f₃(F) = e + 5`. Every facet `K` of `F` has `4 ≤ f₀(K) ≤ 6`
  (`PolytopeSet.finrank_vectorSpan_add_one_le_ncard`;
  `PolytopeSet.ncard_extremePoints_facet_le_six`).
  `CentralAt.exists_complementary_tetrahedra` gives a complementary family `M` with
  `2 (r - |M|) + 2 ≤ f₄(X) ≤ 16`, so `|M| ≥ e - 2 ≥ 2`; its `2 |M|` entries are distinct facets with
  four vertices, so `t₄ ≥ 2 (e - 2)` (`two_mul_card_le_card_tetrahedra`).
* Steps 2 and 3. Per facet, `(f₀(K) - 4) - 1 + [f₀(K) = 4] ≤ θ(K)`: `θ ≥ 0` at a facet with at most
  five vertices (`PolytopeSet.ncard_le_natCard_rank_three_of_ncard_le_five`) and `θ ≥ 1` at a facet
  with six vertices (`PolytopeSet.six_lt_natCard_twoFaces_of_complementary`, as `|M| ≥ 2`). Summing,
  with `∑_K (f₀(K) - 4) = 4v - 4e + u + z` (`PolytopeSet.finsum_ncard_extremePoints_ridges`),
  `∑_K θ(K) = 2u - v - e - g` (`PolytopeSet.finsum_natCard_rank_three_sub_ncard_ridges`) and
  `g = v - 3e + z + u` (`PolytopeSet.toricG2_eq_of_finrank_eq_four`), gives
  `2u - 3 - e - g ≥ g - 2e + 4 + t₄ ≥ g`. This is `D ≥ t₆ ≥ g`, with the identity
  `t₆ - t₄ = g - 2e + 4` of Step 2 folded into the per-facet bound.
* Step 4 (strictness). If `g > 0` and `e + 2g = 2u - 3`, the summed bound is an equality. A facet
  with six vertices exists (otherwise `∑_K (f₀(K) - 4) ≤ r - t₄` forces `g ≤ 0`), and at such a
  facet `R` the per-facet bound is an equality, so `f₂(R) = 7`. Then `R` has a square
  (`PolytopeSet.exists_square_of_natCard_twoFaces_eq_seven`) and `|M| ≤ 2`
  (`PolytopeSet.card_le_two_of_complementary_of_square`), so `e = 4`; but `e = 2u - 3 - 2g` is odd.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The `2 |M|` entries of a complementary family `M` of `Y` are distinct facets with four
vertices (the eight vertex ridge price lemma, Step 1: `t₄ ≥ 2 |M|`). No facet is an entry of two
pairs, and the two entries of a pair have disjoint nonempty vertex sets. -/
private theorem two_mul_card_le_card_tetrahedra {Y : Set E}
    [Fintype {K : Face Y // K.rank = 4}] (M : Finset (Face Y × Face Y))
    (hM : ∀ p ∈ M, p.1.rank = 4 ∧ p.2.rank = 4 ∧ (extremePoints ℝ (p.1 : Set E)).ncard = 4 ∧
      (extremePoints ℝ (p.2 : Set E)).ncard = 4 ∧
      Disjoint (extremePoints ℝ (p.1 : Set E)) (extremePoints ℝ (p.2 : Set E)))
    (hMM : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    2 * M.card ≤ (Finset.univ.filter fun K : {K : Face Y // K.rank = 4} ↦
      (extremePoints ℝ (K.val : Set E)).ncard = 4).card := by
  classical
  -- the two entries of a pair differ
  have hne : ∀ p ∈ M, p.1 ≠ p.2 := fun p hp h ↦ by
    obtain ⟨-, -, h1, -, hd⟩ := hM p hp
    rw [h, disjoint_self, bot_eq_empty] at hd
    rw [h, hd, ncard_empty] at h1
    omega
  -- the entry `p.1` (for `true`) or `p.2` (for `false`) of a pair `p ∈ M`
  let g : M × Bool → {K : {K : Face Y // K.rank = 4} //
      (extremePoints ℝ (K.val : Set E)).ncard = 4} := fun x ↦
    if x.2 then ⟨⟨x.1.val.1, (hM _ x.1.property).1⟩, (hM _ x.1.property).2.2.1⟩
    else ⟨⟨x.1.val.2, (hM _ x.1.property).2.1⟩, (hM _ x.1.property).2.2.2.1⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨p, hp⟩, b⟩ ⟨⟨q, hq⟩, c⟩ h
    have h' := congrArg (fun x ↦ (x.val.val : Face Y)) h
    by_cases hpq : p = q
    · subst hpq
      have := hne p hp
      cases b <;> cases c <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at h'
      · rfl
      · exact absurd h'.symm this
      · exact absurd h' this
      · rfl
    · have := hMM p hp q hq hpq
      cases b <;> cases c <;> simp_all [g]
  have := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_subtype] at this
  omega

/-- **The eight vertex ridge price lemma**: an eight-vertex nonpyramidal facet `F` with `e ≥ 4` of a
centrally symmetric five-polytope with centre `0` and at most sixteen facets has
`e + 2g ≤ 2u - 3`, strictly when `g > 0`, with `e`, `g`, `u` the facet surplus, toric `g₂` and
charge of `F` (the joint resource lemma, the case `e ≥ 4`). -/
theorem CentralAt.joint_resource_of_four_le_facetSurplus {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hm : fv X 5 ≤ 16) {F : Face X} (hF : F.rank = 5)
    (h8 : (extremePoints ℝ (F : Set E)).ncard = 8)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (he : 4 ≤ facetSurplus (F : Set E)) :
    facetSurplus (F : Set E) + 2 * toricG2 (F : Set E) ≤ 2 * charge (F : Set E) - 3 ∧
      (0 < toricG2 (F : Set E) →
        facetSurplus (F : Set E) + 2 * toricG2 (F : Set E) < 2 * charge (F : Set E) - 3) := by
  classical
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  -- Step 1: the complementary family `M`, with `|M| ≥ e - 2 ≥ 2`
  obtain ⟨M, hMr, hMp, hMM⟩ := CentralAt.exists_complementary_tetrahedra hX hfull hc h5 hF h8
  have hM : ∀ p ∈ M, p.1.rank = 4 ∧ p.2.rank = 4 ∧ (extremePoints ℝ (p.1 : Set E)).ncard = 4 ∧
      (extremePoints ℝ (p.2 : Set E)).ncard = 4 ∧
      Disjoint (extremePoints ℝ (p.1 : Set E)) (extremePoints ℝ (p.2 : Set E)) := fun p hp ↦
    let ⟨h1, h2, _, h3, h4, h5, _⟩ := hMp p hp
    ⟨h1, h2, h3, h4, h5⟩
  have hMe : facetSurplus (F : Set E) - 2 ≤ M.card := by
    rw [facetSurplus]
    omega
  have h2 : 2 ≤ M.card := by omega
  have := hFp.finite_face
  have := Fintype.ofFinite {K : Face (F : Set E) // K.rank = 4}
  have hr : facetSurplus (F : Set E) =
      ((Finset.univ : Finset {K : Face (F : Set E) // K.rank = 4}).card : ℤ) - 5 := by
    rw [facetSurplus, Finset.card_univ, Nat.card_eq_fintype_card]
  have hv : vertexSurplus (F : Set E) = 3 := by
    rw [vertexSurplus, h8]
    norm_num
  have ht := two_mul_card_le_card_tetrahedra M hM hMM
  -- the facets of `F`: `4 ≤ f₀ ≤ 6`, `θ ≥ 0` at most five vertices, `θ ≥ 1` at six vertices
  have hK : ∀ K : {K : Face (F : Set E) // K.rank = 4},
      4 ≤ (extremePoints ℝ (K.val : Set E)).ncard ∧ (extremePoints ℝ (K.val : Set E)).ncard ≤ 6 ∧
      ((extremePoints ℝ (K.val : Set E)).ncard ≤ 5 →
        (extremePoints ℝ (K.val : Set E)).ncard ≤ Nat.card {C : Face (K.val : Set E) // C.rank =
            3}) ∧
      ((extremePoints ℝ (K.val : Set E)).ncard = 6 →
        6 < Nat.card {C : Face (K.val : Set E) // C.rank = 3}) := fun K ↦ by
    have hKp : PolytopeSet (K.val : Set E) := K.val.isFaceOf.polytopeSet hFp
    have h3 : finrank ℝ (vectorSpan ℝ (K.val : Set E)) = 3 :=
      K.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) K.property
    have hlo :=
      hKp.finrank_vectorSpan_add_one_le_ncard (K.val.nonempty_of_rank_eq_add_one (k :=
          3) K.property)
    exact ⟨by omega, hFp.ncard_extremePoints_facet_le_six h4 h8 hnp K.property,
      hKp.ncard_le_natCard_rank_three_of_ncard_le_five h3,
      hFp.six_lt_natCard_twoFaces_of_complementary h4 h8 M hM hMM h2 K.property⟩
  -- Steps 2 and 3: the per-facet bound `(f₀ - 4) - 1 + [f₀ = 4] ≤ θ`, summed
  have hpt : ∀ K : {K : Face (F : Set E) // K.rank = 4},
      (((extremePoints ℝ (K.val : Set E)).ncard : ℤ) - 4) - 1 +
          (if (extremePoints ℝ (K.val : Set E)).ncard = 4 then 1 else 0) ≤
        (Nat.card {C : Face (K.val : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K.val : Set E)).ncard := fun K ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hK K
    split_ifs with h <;> omega
  have hA := hFp.finsum_ncard_extremePoints_ridges h4
  have hD := hFp.finsum_natCard_rank_three_sub_ncard_ridges h4
  have hg := hFp.toricG2_eq_of_finrank_eq_four h4
  rw [finsum_eq_sum_of_fintype] at hA hD
  have hsum : ∑ K : {K : Face (F : Set E) // K.rank = 4},
      ((((extremePoints ℝ (K.val : Set E)).ncard : ℤ) - 4) - 1 +
        (if (extremePoints ℝ (K.val : Set E)).ncard = 4 then 1 else 0)) =
      4 * vertexSurplus (F : Set E) - 4 * facetSurplus (F : Set E) + charge (F : Set E) +
        flagDefect (F : Set E) -
        (Finset.univ : Finset {K : Face (F : Set E) // K.rank = 4}).card +
        (Finset.univ.filter fun K : {K : Face (F : Set E) // K.rank = 4} ↦
          (extremePoints ℝ (K.val : Set E)).ncard = 4).card := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_boole, hA,
      nsmul_eq_mul, mul_one]
  have hle := Finset.sum_le_sum (s := Finset.univ) fun K _ ↦ hpt K
  rw [hsum, hD] at hle
  refine ⟨by omega, fun hg0 ↦ ?_⟩
  -- Step 4: equality would give a six-vertex facet with seven two-faces, hence `e = 4`
  by_contra hlt
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : {K : Face (F : Set E) // K.rank = 4},
      (extremePoints ℝ (K₀.val : Set E)).ncard = 6 := by
    by_contra hno
    simp only [not_exists] at hno
    have hle' := Finset.sum_le_sum (s := Finset.univ)
      fun (K : {K : Face (F : Set E) // K.rank = 4}) _ ↦ (show
      (((extremePoints ℝ (K.val : Set E)).ncard : ℤ) - 4) - 1 +
          (if (extremePoints ℝ (K.val : Set E)).ncard = 4 then 1 else 0) ≤ 0 by
        obtain ⟨h1, h2, -, -⟩ := hK K
        have := hno K
        split_ifs <;> omega)
    rw [hsum, Finset.sum_const_zero] at hle'
    omega
  have h7 : Nat.card {C : Face (K₀.val : Set E) // C.rank = 3} = 7 := by
    obtain ⟨-, -, -, h6⟩ := hK K₀
    have h6 := h6 hK₀
    by_contra h7
    have hlt' := Finset.sum_lt_sum (s := Finset.univ) (fun K _ ↦ hpt K)
      ⟨K₀, Finset.mem_univ _, by split_ifs <;> omega⟩
    rw [hsum, hD] at hlt'
    omega
  obtain ⟨Q, hQ, hQ4⟩ :=
      (K₀.val.isFaceOf.polytopeSet hFp).exists_square_of_natCard_twoFaces_eq_seven
    (K₀.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) K₀.property) hK₀ h7
  have hM2 := hFp.card_le_two_of_complementary_of_square h4 h8 M hM hMM K₀.property hK₀ hQ hQ4
  omega

end KalaiD5
