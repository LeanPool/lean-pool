/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.FullFacetPrices
public import LeanPool.KalaiD5.LocalGeometry.ComplementaryTetrahedra
public import LeanPool.KalaiD5.LocalGeometry.EightFacetZeroStress
public import LeanPool.KalaiD5.LocalGeometry.EightVertexRidgePrice
public import LeanPool.KalaiD5.LocalGeometry.NonfullTransport

/-!
# The joint resource price of a facet of a sixteen-vertex shore

* `CentralAt.joint_resource`: every facet `F` of a centred five-polytope `X` with sixteen
  vertices, at most sixteen facets and fewer than `64` edges, with no full facet of type
  `Δ₃ × Δ₁` or a pyramid, satisfies `e + 2g ≤ 2u - v + [v = 2]`, strictly when `g > 0`, where
  `e`, `g`, `u`, `v` are the facet surplus, toric `g₂`, charge and vertex surplus of `F`.
* `CentralAt.joint_resource_sum`: at sixteen facets the node sums satisfy
  `S + 2G ≤ 2U - 2B + 24`, strictly when `G > 0`.

The proof of the first is a case analysis on the vertex count of `F`. At eight vertices (`v = 3`,
`F` full), `u, e ≥ 3` (`three_le_charge_and_facetSurplus_of_isFullFacet`); at `e = 3` a
complementary
tetrahedral pair gives `g = 0` (`toricG2_eq_zero_of_disjoint_facets`), and at `e ≥ 4` the ridge
moments give the price (`joint_resource_of_four_le_facetSurplus`). Otherwise `F` has at most seven
vertices, so `e ≤ 2` by transport (`two_mul_natCard_ridges_add_two_le_of_ncard_le_seven`), `g = 0`
by diagonal packing, and the price follows from the signatures of charge zero and one.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Joint resource**: every facet of a sixteen-vertex shore with at most sixteen facets
and fewer than `64` edges satisfies `e + 2g ≤ 2u - v + [v = 2]`, strictly when `g > 0`. -/
theorem CentralAt.joint_resource [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 ≤ 16) (h64 : fv X 2 < 64)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hF : F.rank = 5) :
    facetSurplus (F : Set E) + 2 * toricG2 (F : Set E) ≤
        2 * charge (F : Set E) - vertexSurplus (F : Set E) +
          (if vertexSurplus (F : Set E) = 2 then 1 else 0) ∧
      (0 < toricG2 (F : Set E) →
        facetSurplus (F : Set E) + 2 * toricG2 (F : Set E) <
          2 * charge (F : Set E) - vertexSurplus (F : Set E) +
            (if vertexSurplus (F : Set E) = 2 then 1 else 0)) := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have hB : 2 * (extremePoints ℝ (F : Set E)).ncard ≤ 16 :=
    h16 ▸ CentralAt.two_mul_ncard_facet_le hX hfull hc h5 ⟨F, hF⟩
  have h5le : 5 ≤ (extremePoints ℝ (F : Set E)).ncard := by
    have h := hFp.finrank_vectorSpan_add_one_le_ncard (F.nonempty_of_rank_eq_add_one (k := 4) hF)
    rw [h4] at h
    exact h
  have hu0 := hFp.charge_nonneg_of_finrank_eq_four h4
  have he0 := hFp.facetSurplus_nonneg h4
  have hg0 := hFp.toricG2_nonneg (by omega)
  by_cases h8 : (extremePoints ℝ (F : Set E)).ncard = 8
  · -- the full case: `v = 3`, `u, e ≥ 3`
    have hv : vertexSurplus (F : Set E) = 3 := by simp only [vertexSurplus, h8]; norm_num
    have hif : (if vertexSurplus (F : Set E) = 2 then (1 : ℤ) else 0) = 0 := by simp [hv]
    rw [hif]
    have hfF : IsFullFacet F := hc.isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull
      (by rw [hF, h5]) (by omega)
    obtain ⟨hu3, he3⟩ := hc.three_le_charge_and_facetSurplus_of_isFullFacet hX hfull h5 h16 h64
      hA hpyr hfF
    rcases (show facetSurplus (F : Set E) = 3 ∨ 4 ≤ facetSurplus (F : Set E) by omega)
      with he | he
    · -- `e = 3`: transport gives a complementary pair, so `g = 0`
      obtain ⟨M, hcard, hM, -⟩ := hc.exists_complementary_tetrahedra hX hfull h5 hF h8
      have hr : (Nat.card {R : Face (F : Set E) // R.rank = 4} : ℤ) = 8 := by
        simp only [facetSurplus] at he
        omega
      obtain ⟨p, hp⟩ : M.Nonempty := by
        rw [← Finset.card_pos]
        omega
      obtain ⟨hp1, hp2, -, -, -, hpd, -⟩ := hM p hp
      have hg := hFp.toricG2_eq_zero_of_disjoint_facets h4 hv he hp1 hp2 hpd
      exact ⟨by omega, fun h ↦ by omega⟩
    · -- `e ≥ 4`: the ridge moments
      have h := hc.joint_resource_of_four_le_facetSurplus hX hfull h5 hm hF h8 (hpyr F hfF) he
      exact ⟨by omega, fun hg ↦ by have := h.2 hg; omega⟩
  · -- the nonfull case: `v ≤ 2`, no two disjoint ridges, so `e ≤ 2`
    have h7 : (extremePoints ℝ (F : Set E)).ncard ≤ 7 := by omega
    have hT := hc.two_mul_natCard_ridges_add_two_le_of_ncard_le_seven hX hfull h5 hF h7
    have he2 : facetSurplus (F : Set E) ≤ 2 := by simp only [facetSurplus]; omega
    have hv2 : vertexSurplus (F : Set E) ≤ 2 := by simp only [vertexSurplus]; omega
    have hv0 : 0 ≤ vertexSurplus (F : Set E) := by simp only [vertexSurplus]; omega
    have hb := hFp.four_mul_toricG2_le_of_finrank_eq_four h4
    have hd := hFp.two_mul_toricG2_le_of_finrank_eq_four h4
    have hpk := hFp.disjointFacetPairs_add_le_charge h4
    have hD : (0 : ℤ) ≤ disjointFacetPairs (F : Set E) := Int.natCast_nonneg _
    -- `g = 0`: diagonal packing (local bounds (b), (d)) and packing
    have hg : toricG2 (F : Set E) = 0 := by
      obtain ⟨v, hv⟩ : ∃ v, vertexSurplus (F : Set E) = v := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, facetSurplus (F : Set E) = e := ⟨_, rfl⟩
      rw [hv] at hb hd hv2 hv0
      rw [he] at hpk he2 he0
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      have he' : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases hv' with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
        norm_num at hb hd hpk <;> omega
    have hprice : facetSurplus (F : Set E) ≤ 2 * charge (F : Set E) - vertexSurplus (F : Set E) +
        (if vertexSurplus (F : Set E) = 2 then 1 else 0) := by
      rcases (show charge (F : Set E) = 0 ∨ charge (F : Set E) = 1 ∨ 2 ≤ charge (F : Set E) by
        omega) with hu | hu | hu
      · obtain ⟨-, h⟩ := hFp.signature_of_charge_eq_zero h4 hu (by omega)
        rcases h with ⟨hv', he', -⟩ | ⟨hv', -⟩ | ⟨hv', -⟩ <;> split_ifs <;> omega
      · obtain ⟨he1, -, h⟩ := hFp.signature_of_charge_eq_one h4 hu (by omega)
        rcases h with ⟨hv', -⟩ | ⟨hv', -⟩ <;> split_ifs <;> omega
      · split_ifs <;> omega
    rw [hg]
    exact ⟨by omega, fun h ↦ absurd h (lt_irrefl 0)⟩

/-- **Joint resource sum**: the node sum of the joint resource price over a shore with sixteen
vertices and sixteen facets, `S + 2 G ≤ 2 U - 2 B + 24`, strictly when `G > 0`. -/
theorem CentralAt.joint_resource_sum [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 16) (h64 : fv X 2 < 64)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
        2 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
      2 * chargeSum X - 2 * ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π +
        24 ∧
    (0 < ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π →
      ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
          2 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π <
        2 * chargeSum X -
          2 * ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π + 24) := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  let a : AntipodalPairs X 5 → ℤ := fun π ↦
    pairLift facetSurplus facetSurplus_neg π + 2 * pairLift toricG2 toricG2_neg π
  let b : AntipodalPairs X 5 → ℤ := fun π ↦
    2 * pairCharge π - 2 * pairLift vertexSurplus vertexSurplus_neg π + 3
  have hpt : ∀ π, a π ≤ b π ∧ (0 < pairLift toricG2 toricG2_neg π → a π < b π) := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      have e1 : a (Quotient.mk _ G) =
          facetSurplus (G.val : Set E) + 2 * toricG2 (G.val : Set E) := rfl
      have e2 : b (Quotient.mk _ G) =
          2 * charge (G.val : Set E) - 2 * vertexSurplus (G.val : Set E) + 3 := rfl
      have e3 : pairLift toricG2 toricG2_neg (Quotient.mk (antipodalSetoid X 5) G) =
          toricG2 (G.val : Set E) := rfl
      rw [e1, e2, e3]
      have hv3 : vertexSurplus (G.val : Set E) ≤ 3 := by
        have := h16 ▸ CentralAt.two_mul_ncard_facet_le hX hfull hc h5 G
        simp only [vertexSurplus]
        omega
      obtain ⟨h1, h2⟩ := hc.joint_resource hX hfull h5 h16 hm.le h64 hA hpyr G.property
      have hif : (if vertexSurplus (G.val : Set E) = 2 then (1 : ℤ) else 0) ≤
          3 - vertexSurplus (G.val : Set E) := by
        split_ifs <;> omega
      exact ⟨by omega, fun h ↦ by have := h2 h; omega⟩
  have hcard : (Fintype.card (AntipodalPairs X 5) : ℤ) = 8 := by
    have h2 := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by omega)
      (by rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5])
    have hfv : Nat.card {G : Face X // G.rank = 5} = 16 := by exact_mod_cast hm
    rw [← Nat.card_eq_fintype_card]
    omega
  have hS : ∑ π, a π = ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
      2 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π := by
    simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, finsum_eq_sum_of_fintype]
  have hT : ∑ π, b π = 2 * chargeSum X -
      2 * ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π + 24 := by
    simp only [b, chargeSum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, finsum_eq_sum_of_fintype, nsmul_eq_mul, hcard]
    ring
  refine ⟨?_, fun hG ↦ ?_⟩
  · rw [← hS, ← hT]
    exact Finset.sum_le_sum fun π _ ↦ (hpt π).1
  · obtain ⟨π, hπ⟩ : ∃ π, 0 < pairLift toricG2 toricG2_neg π := by
      by_contra hno
      simp only [not_exists, not_lt] at hno
      have : ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤ 0 := by
        rw [finsum_eq_sum_of_fintype]
        exact Finset.sum_nonpos fun π _ ↦ hno π
      omega
    rw [← hS, ← hT]
    exact Finset.sum_lt_sum (fun π _ ↦ (hpt π).1) ⟨π, Finset.mem_univ _, (hpt π).2 hπ⟩

end KalaiD5
