/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Counting.SlackBudget
public import LeanPool.KalaiD5.Endpoints.RowSixteenTwentyFour
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound
public import LeanPool.KalaiD5.LocalGeometry.EightVertexSignatures
public import LeanPool.KalaiD5.LocalGeometry.P0Antipodes
public import LeanPool.KalaiD5.LocalGeometry.RidgeSquareBound
public import LeanPool.KalaiD5.LocalGeometry.RidgeSquareSmall
public import LeanPool.KalaiD5.LocalGeometry.SquareWeightNeg
public import LeanPool.KalaiD5.Recognition.SectionFacet

/-!
# The pointwise ridge-square bound and its sum over the facets

`X` is a full-dimensional polytope in a five-dimensional space, centred at `0`, with `f₀(X) = 16`
and `f₂(X) ≤ 60`; facets are the faces of rank `5`. Write `e`, `g`, `v`, `u`, `κ` for the
facet surplus, `g₂^tor`, vertex surplus, charge and square cost, and `η` for the number of
triangular-bipyramid facets of a facet (`η[·]`, as in QQ).
* `CentralAt.ridge_square_local`: for each facet `F`, `e - 1 + g + η ≤ 3` if `v = 0`, `≤ κ` if
  `u ≥ 2`, and `≤ 0` otherwise. The cases `v = 0`, `v = 1`, `v = 2`, `v = 3` (a full facet, with the
  full-facet signatures) and `u ≤ 1` are the local lemmas of `RidgeSquareBound.lean`.
* `CentralAt.ridge_square_price_bipyramids`: the sum of the local bound over the facets, counted by
  antipodal pairs (`CentralAt.finsum_eq_two_mul_finsum_pairLift`; the right-hand side is
  negation-invariant by `vertexSurplus_neg`, `charge_neg`, `squareCost_neg`). Doubled, because the
  facet sum of `η` is not descended to pairs.

The hypothesis `h60` is used only to contradict `64 ≤ f₂(X)`, which
`sixty_four_le_natCard_edges_of_isFullFacet_P0` gives for a full facet with signature `P₀`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

-- `η[Y]`: the triangular-bipyramid facets of `Y` (five vertices, six `2`-faces), as in
-- QQ (`SquareIncidence.lean`); `Δ[Y]`: the moment `∑_K (f₂(K) - f₀(K))` over them.
local notation "η[" Y "]" => (Nat.card {K : Face Y // Face.rank K = 4 ∧
  Set.ncard (extremePoints ℝ (SetLike.coe K)) = 5 ∧
    Nat.card {C : Face (SetLike.coe K) // Face.rank C = 3} = 6} : ℤ)

/-- Ridge square price (i): `κ̂_F ≥ e_F - 1 + g_F + η(F)`. -/
theorem CentralAt.ridge_square_local {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
    (h60 : fv X 2 ≤ 60)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hκ : ∀ F : Face X, IsFullFacet F → 0 < squareCost (F : Set E)) {F : Face X}
    (hF : F.rank = 5) :
    facetSurplus (F : Set E) - 1 + toricG2 (F : Set E) + η[(F : Set E)] ≤
      if vertexSurplus (F : Set E) = 0 then 3
      else if 2 ≤ charge (F : Set E) then squareCost (F : Set E) else 0 := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have hFX : (F : Set E) ≠ X := fun h ↦ by
    rw [h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5] at h4
    omega
  have hB : 2 * (extremePoints ℝ (F : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
    hc.two_mul_ncard_extremePoints_le_of_isFaceOf hX F.isFaceOf hFX
  rw [h16] at hB
  have hv3 : vertexSurplus (F : Set E) ≤ 3 := by simp only [vertexSurplus]; omega
  have hv0 := hFp.vertexSurplus_nonneg h4
  have hu0 := hFp.charge_nonneg_of_finrank_eq_four h4
  have hv2u : vertexSurplus (F : Set E) ≤ 2 * charge (F : Set E) := by
    rcases hc.vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen hX hfull h5 h16 hF with
      h | ⟨hfF, hcF⟩
    · exact h.1
    · exact absurd hcF (hA F hfF)
  have h2 : fv X 2 = Nat.card {K : Face X // K.rank = 2} := rfl
  have hη0 : (0 : ℤ) ≤ η[(F : Set E)] := Int.natCast_nonneg _
  by_cases hv : vertexSurplus (F : Set E) = 0
  · simp only [hv, ↓reduceIte]
    obtain ⟨he, hη⟩ := hFp.natCard_bipyramids_eq_zero_of_vertexSurplus_eq_zero h4 hv
    have hg := (hFp.squareCost_eq_three_of_vertexSurplus_eq_zero h4 hv).2.1
    omega
  simp only [hv, ↓reduceIte]
  by_cases hu : 2 ≤ charge (F : Set E)
  · simp only [hu, ↓reduceIte]
    rcases (by omega : vertexSurplus (F : Set E) = 1 ∨ vertexSurplus (F : Set E) = 2 ∨
        vertexSurplus (F : Set E) = 3) with h1 | h2' | h3
    · exact hFp.ridge_square_local_of_vertexSurplus_eq_one h4 h1 (by omega)
    · exact (hFp.ridge_square_local_of_vertexSurplus_eq_two h4 h2' hu).1
    · have h8 : 2 * (extremePoints ℝ (F : Set E)).ncard = (extremePoints ℝ X).ncard := by
        simp only [vertexSurplus] at h3; omega
      have hfF : IsFullFacet F :=
        hc.isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull (hF.trans h5.symm) h8
      have hnp := hpyr F hfF
      rcases (by omega : charge (F : Set E) = 2 ∨ 3 ≤ charge (F : Set E)) with hu2 | hu3
      · obtain ⟨he, hz, hg | hg⟩ := hFp.signature_of_charge_eq_two_of_eight h4 h3 hu2
        · have := hc.sixty_four_le_natCard_edges_of_isFullFacet_P0 hX hfull h5 hfF h3 hu2
            (by omega) he hnp
          omega
        · exact (hFp.ridge_square_local_of_charge_eq_two h4 h3 hnp hu2 (by omega)).1
      · exact hFp.ridge_square_local_of_vertexSurplus_eq_three h4 h3 hnp hu3 (hκ F hfF)
  · simp only [hu, ↓reduceIte]
    have hu1 : charge (F : Set E) = 1 := by omega
    obtain ⟨he, hg, -⟩ := hFp.signature_of_charge_eq_one h4 hu1 hv3
    have hη := hFp.natCard_bipyramids_eq_zero_of_charge_eq_one h4 hu1 hv3
    omega

/-- The local right-hand side as a function of the facet. -/
private noncomputable def ridgeBound (Y : Set E) : ℤ :=
  if vertexSurplus Y = 0 then 3 else if 2 ≤ charge Y then squareCost Y else 0

omit [FiniteDimensional ℝ E] in
private theorem ridgeBound_neg (Y : Set E) : ridgeBound (-Y) = ridgeBound Y := by
  simp only [ridgeBound, vertexSurplus_neg, charge_neg, squareCost_neg]

omit [FiniteDimensional ℝ E] in
/-- On an antipodal pair of facets, `ridgeBound` splits into the pairs with `v = 0` (value `3`) and
the pairs with `2 ≤ u` (value `κ`); the two classes are disjoint, since `v = 0` gives `u = 0`. -/
private theorem finsum_pairLift_ridgeBound {X : Set E} (hX : PolytopeSet X)
    (h4 : ∀ F : Face X, F.rank = 5 → finrank ℝ (vectorSpan ℝ (F : Set E)) = 4) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift ridgeBound ridgeBound_neg π =
      3 * (Nat.card {π : AntipodalPairs X 5 //
            pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
        ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
          pairLift squareCost squareCost_neg π.val := by
  have : Finite (AntipodalPairs X 5) := by
    have := hX.finite_face
    exact Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 5)
  classical
  have hpt : ∀ π : AntipodalPairs X 5, pairLift ridgeBound ridgeBound_neg π =
      (if pairLift vertexSurplus vertexSurplus_neg π = 0 then 3 else 0) +
        if 2 ≤ pairCharge π then pairLift squareCost squareCost_neg π else 0 := by
    refine Quotient.ind fun G ↦ ?_
    have hG := G.property
    have hFp : PolytopeSet ((G : Face X) : Set E) := (G : Face X).isFaceOf.polytopeSet hX
    simp only [pairCharge_eq_pairLift, pairLift_mk, ridgeBound]
    by_cases hv : vertexSurplus ((G : Face X) : Set E) = 0
    · have := (hFp.squareCost_eq_three_of_vertexSurplus_eq_zero (h4 _ hG) hv).1
      simp [hv, this]
    · simp only [hv, ite_false, zero_add]
      congr
  simp only [hpt, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [← Finset.sum_filter, Finset.sum_subtype]
    intro x
    simp

/-- Ridge square price (ii), first inequality, doubled:
`2 (X - p + G) + ∑_F η(F) ≤ 2 K`, the sum of `η` over all facets counting each node twice. -/
theorem CentralAt.ridge_square_price_bipyramids {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h60 : fv X 2 ≤ 60)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hκ : ∀ F : Face X, IsFullFacet F → 0 < squareCost (F : Set E)) :
    2 * (∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
          (Nat.card (AntipodalPairs X 5) : ℤ) +
          ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π) +
        ∑ᶠ F : {F : Face X // F.rank = 5}, η[((F : Face X) : Set E)] ≤
      2 * (3 * (Nat.card {π : AntipodalPairs X 5 //
            pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
          ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
            pairLift squareCost squareCost_neg π.val) := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have h4 : ∀ F : Face X, F.rank = 5 → finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := fun F hF ↦
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have hfin := hX.finite_face
  have : Finite {F : Face X // F.rank = 5} := Subtype.finite
  have := Fintype.ofFinite {F : Face X // F.rank = 5}
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 5)
  have hsum : ∑ᶠ F : {F : Face X // F.rank = 5},
      (facetSurplus ((F : Face X) : Set E) - 1 + toricG2 ((F : Face X) : Set E) +
        η[((F : Face X) : Set E)]) ≤
      ∑ᶠ F : {F : Face X // F.rank = 5}, ridgeBound ((F : Face X) : Set E) := by
    simp only [finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun F _ ↦
      hc.ridge_square_local hX hfull h5 h16 h60 hA hpyr hκ F.property
  have hE := hc.finsum_eq_two_mul_finsum_pairLift hX (k := 5) (by norm_num) hd.ge
    facetSurplus facetSurplus_neg
  have hG := hc.finsum_eq_two_mul_finsum_pairLift hX (k := 5) (by norm_num) hd.ge
    toricG2 toricG2_neg
  have h1 := hc.finsum_eq_two_mul_finsum_pairLift hX (k := 5) (by norm_num) hd.ge
    (fun _ ↦ (1 : ℤ)) fun _ ↦ rfl
  have hR := hc.finsum_eq_two_mul_finsum_pairLift hX (k := 5) (by norm_num) hd.ge
    ridgeBound ridgeBound_neg
  rw [finsum_pairLift_ridgeBound hX h4] at hR
  have hL : ∑ᶠ F : {F : Face X // F.rank = 5},
      (facetSurplus ((F : Face X) : Set E) - 1 + toricG2 ((F : Face X) : Set E) +
        η[((F : Face X) : Set E)]) =
      ∑ᶠ F : {F : Face X // F.rank = 5}, facetSurplus ((F : Face X) : Set E) -
        ∑ᶠ F : {F : Face X // F.rank = 5}, (1 : ℤ) +
        ∑ᶠ F : {F : Face X // F.rank = 5}, toricG2 ((F : Face X) : Set E) +
        ∑ᶠ F : {F : Face X // F.rank = 5}, η[((F : Face X) : Set E)] := by
    simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcard : ∑ᶠ π : AntipodalPairs X 5,
      pairLift (fun _ ↦ (1 : ℤ)) (fun _ ↦ rfl) π = Nat.card (AntipodalPairs X 5) := by
    have : ∀ π : AntipodalPairs X 5, pairLift (fun _ ↦ (1 : ℤ)) (fun _ ↦ rfl) π = 1 :=
      Quotient.ind fun _ ↦ rfl
    simp [this, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  rw [hL, hE, hG, h1, hR, hcard] at hsum
  linarith

end KalaiD5
