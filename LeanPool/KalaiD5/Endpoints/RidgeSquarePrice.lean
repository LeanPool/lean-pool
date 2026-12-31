/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.FullFacetSquareCost
public import LeanPool.KalaiD5.Endpoints.RidgeSquareAmbient
public import LeanPool.KalaiD5.Endpoints.RidgeSquarePointwise
public import LeanPool.KalaiD5.Endpoints.RowSixteenSixteen
public import LeanPool.KalaiD5.Endpoints.TwoFullJEdge
public import LeanPool.KalaiD5.LocalGeometry.ComplementaryTetrahedra
public import LeanPool.KalaiD5.LocalGeometry.RidgeSquareEquality
public import LeanPool.KalaiD5.LocalGeometry.SaturatedPrism
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections
public import LeanPool.KalaiD5.Recognition.StackedPrism.Full

/-!
# The square-cost bound from ridge incidences

`X` is a full-dimensional polytope in a five-dimensional space, centred at `0`, with `f₀(X) = 16`,
`f₄(X) ≤ 20` and `f₁(X) ≤ 60`; facets are the faces of rank `5`. Write `e`, `g`, `v`, `u`, `κ`
for the facet surplus, `g₂^tor`, vertex surplus, charge and square cost of a facet, `η` for its
number of triangular-bipyramid facets, and `κ̂ = 3` if `v = 0`, `κ` if `u ≥ 2`, `0` otherwise.
Over the `p` antipodal pairs of facets, `X - p + G` is the sum of `e - 1 + g` and `K` the sum of
`κ̂`.
* `CentralAt.ridge_square_price`: (ii) `X - p + G ≤ K`, from the doubled form
  `ridge_square_price_bipyramids`, since `η ≥ 0`; (iii) if `X` has a full facet and `f₁(X) < 60`,
  then `X - p + G + 1 ≤ K`. For (iii), `K ≤ X - p + G` makes the nonnegative facet defects
  `κ̂ - (e - 1 + g + η)` and `η` vanish (E). Following note (R), every full facet then has
  `u ≥ 3` (`u = 2` gives `P₀`, excluded by `f₁ < 64`, or `P₁`, excluded by
  `ridge_square_local_of_charge_eq_two`), so it is of one of the kinds of `ridge_square_eq_cases`.
  Step 1 excludes (e3) by `exists_isStacking_of_saturated` and
  `le_fv_two_of_isFullFacet_stackedPrism` at `h = 1`; Step 2 excludes (e4p) by
  `false_of_pentagonal_pyramid_ridge`; Step 3 excludes (e4J) through the ridge neighbour `N`
  (`existsUnique_ridge_neighbour`, `isFullFacet_or_isPyramid_of_ridge`): a full `N` gives
  `f₁(X) ≥ 62` (`forty_six_add_two_mul_le_fv_two_of_isFullFacet_of_isFullFacet`), a pyramid `N`
  has a positive defect. So every full facet has `u = 5` and `f₁ = 21`, and Step 5
  (`exists_complementary_tetrahedra`, `isFullFacet_and_le_fv_two_of_tetrahedra`) gives
  `f₁(X) ≥ 60`.
* `CentralAt.ridge_square_price_of_fv_five_le_sixteen`: at `f₄(X) ≤ 16` the hypothesis `hκ` is
  discharged by `three_le_squareCost_of_isFullFacet` (full cost gap (b)).
* `CentralAt.ridge_square_price_of_fv_five_le_eighteen`: at `f₄(X) ≤ 18` the hypothesis `hκ` is
  discharged by `three_le_squareCost_of_isFullFacet_of_fv_five_le_eighteen`
  (full facet prices (b)); the automatic form (a).

All counts are in `ℤ`; the faces are geometric faces.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

-- `η[Y]`: the triangular-bipyramid facets of `Y` (five vertices, six `2`-faces), as in
-- QQ (`SquareIncidence.lean`).
local notation "η[" Y "]" => (Nat.card {K : Face Y // Face.rank K = 4 ∧
  Set.ncard (extremePoints ℝ (SetLike.coe K)) = 5 ∧
    Nat.card {C : Face (SetLike.coe K) // Face.rank C = 3} = 6} : ℤ)

/-! ### The facet sum at equality -/

/-- `κ̂`, the local right-hand side, as a function of the facet. -/
private noncomputable def squareBound (Y : Set E) : ℤ :=
  if vertexSurplus Y = 0 then 3 else if 2 ≤ charge Y then squareCost Y else 0

omit [FiniteDimensional ℝ E] in
private theorem squareBound_neg (Y : Set E) : squareBound (-Y) = squareBound Y := by
  simp only [squareBound, vertexSurplus_neg, charge_neg, squareCost_neg]

omit [FiniteDimensional ℝ E] in
/-- On an antipodal pair of facets, `squareBound` splits into the pairs with `v = 0` (value `3`)
and the pairs with `2 ≤ u` (value `κ`); the two classes are disjoint, since `v = 0` gives
`u = 0`. -/
private theorem finsum_pairLift_squareBound {X : Set E} (hX : PolytopeSet X)
    (h4 : ∀ F : Face X, F.rank = 5 → finrank ℝ (vectorSpan ℝ (F : Set E)) = 4) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift squareBound squareBound_neg π =
      3 * (Nat.card {π : AntipodalPairs X 5 //
            pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
        ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
          pairLift squareCost squareCost_neg π.val := by
  have : Finite (AntipodalPairs X 5) := by
    have := hX.finite_face
    exact Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 5)
  classical
  have hpt : ∀ π : AntipodalPairs X 5, pairLift squareBound squareBound_neg π =
      (if pairLift vertexSurplus vertexSurplus_neg π = 0 then 3 else 0) +
        if 2 ≤ pairCharge π then pairLift squareCost squareCost_neg π else 0 := by
    refine Quotient.ind fun G ↦ ?_
    have hG := G.property
    have hFp : PolytopeSet ((G : Face X) : Set E) := (G : Face X).isFaceOf.polytopeSet hX
    simp only [pairCharge_eq_pairLift, pairLift_mk, squareBound]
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

/-- (E) of ridge square price (iii): if `K ≤ X - p + G`, then every facet has
`e - 1 + g = κ̂` and `η = 0`. The facet defects `κ̂ - (e - 1 + g) ≥ η ≥ 0`
(`ridge_square_local`) sum to `2 (K - (X - p + G)) ≤ 0`. -/
private theorem ridge_square_eq_of_le {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
    (h60 : fv X 2 ≤ 60)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hκ : ∀ F : Face X, IsFullFacet F → 0 < squareCost (F : Set E))
    (hle : 3 * (Nat.card {π : AntipodalPairs X 5 //
            pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
          ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
            pairLift squareCost squareCost_neg π.val ≤
        ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
          (Nat.card (AntipodalPairs X 5) : ℤ) +
          ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π)
    {F : Face X} (hF : F.rank = 5) :
    facetSurplus (F : Set E) - 1 + toricG2 (F : Set E) = squareBound (F : Set E) ∧
      η[(F : Set E)] = 0 := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have h4 : ∀ F : Face X, F.rank = 5 → finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := fun F hF ↦
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have hfin := hX.finite_face
  have : Finite {F : Face X // F.rank = 5} := Subtype.finite
  have := Fintype.ofFinite {F : Face X // F.rank = 5}
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 5)
  have hE := hc.finsum_eq_two_mul_finsum_pairLift hX (k := 5) (by norm_num) hd.ge
    facetSurplus facetSurplus_neg
  have hG := hc.finsum_eq_two_mul_finsum_pairLift hX (k := 5) (by norm_num) hd.ge
    toricG2 toricG2_neg
  have h1 := hc.finsum_eq_two_mul_finsum_pairLift hX (k := 5) (by norm_num) hd.ge
    (fun _ ↦ (1 : ℤ)) fun _ ↦ rfl
  have hR := hc.finsum_eq_two_mul_finsum_pairLift hX (k := 5) (by norm_num) hd.ge
    squareBound squareBound_neg
  rw [finsum_pairLift_squareBound hX h4] at hR
  have hcard : ∑ᶠ π : AntipodalPairs X 5,
      pairLift (fun _ ↦ (1 : ℤ)) (fun _ ↦ rfl) π = Nat.card (AntipodalPairs X 5) := by
    have : ∀ π : AntipodalPairs X 5, pairLift (fun _ ↦ (1 : ℤ)) (fun _ ↦ rfl) π = 1 :=
      Quotient.ind fun _ ↦ rfl
    simp [this, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  rw [hcard] at h1
  -- the facet defect `t = κ̂ - (e - 1 + g)`, at least `η ≥ 0`
  let t : {F : Face X // F.rank = 5} → ℤ := fun F ↦
    squareBound ((F : Face X) : Set E) -
      (facetSurplus ((F : Face X) : Set E) - 1 + toricG2 ((F : Face X) : Set E))
  have ht : ∀ F : {F : Face X // F.rank = 5}, η[((F : Face X) : Set E)] ≤ t F := fun F ↦ by
    have := hc.ridge_square_local hX hfull h5 h16 h60 hA hpyr hκ F.property
    simp only [t, squareBound]
    linarith
  have hnn : ∀ F : {F : Face X // F.rank = 5}, 0 ≤ t F := fun F ↦
    (Int.natCast_nonneg _).trans (ht F)
  have hsum : ∑ F : {F : Face X // F.rank = 5}, t F =
      ∑ᶠ F : {F : Face X // F.rank = 5}, squareBound ((F : Face X) : Set E) -
        (∑ᶠ F : {F : Face X // F.rank = 5}, facetSurplus ((F : Face X) : Set E) -
          ∑ᶠ F : {F : Face X // F.rank = 5}, (1 : ℤ) +
          ∑ᶠ F : {F : Face X // F.rank = 5}, toricG2 ((F : Face X) : Set E)) := by
    simp only [t, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum0 : ∑ F : {F : Face X // F.rank = 5}, t F = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun F _ ↦ hnn F)
    rw [hsum, hE, hG, h1, hR]
    linarith
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun F _ ↦ hnn F).1 hsum0 ⟨F, hF⟩
    (Finset.mem_univ _)
  have hη := ht ⟨F, hF⟩
  have hη0 : (0 : ℤ) ≤ η[(F : Set E)] := Int.natCast_nonneg _
  simp only [t] at h0 hη
  exact ⟨by linarith, by linarith⟩

/-! ### The full facets at equality -/

/-- At equality (E), a full facet `F` has `κ = e - 1 + g` and `η = 0`, and `u ≥ 3` by note (R):
`u ≥ 2` (`two_le_charge_of_isFullFacet`), and at `u = 2` the signature is `P₀` (`f₁(X) ≥ 64`,
`sixty_four_le_natCard_edges_of_isFullFacet_P0`) or `P₁` (positive defect at `η = 0`,
`ridge_square_local_of_charge_eq_two`). So `ridge_square_eq_cases` applies. -/
private theorem ridge_square_cases_of_eq {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
    (h60 : fv X 2 ≤ 60)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hκ : ∀ F : Face X, IsFullFacet F → 0 < squareCost (F : Set E))
    (hE : ∀ F : Face X, F.rank = 5 →
      facetSurplus (F : Set E) - 1 + toricG2 (F : Set E) = squareBound (F : Set E) ∧
        η[(F : Set E)] = 0)
    {F : Face X} (hF : IsFullFacet F) :
    (charge (F : Set E) = 3 ∧ toricG2 (F : Set E) = 0 ∧ facetSurplus (F : Set E) = 4) ∨
      (charge (F : Set E) = 4 ∧ toricG2 (F : Set E) = 0 ∧ facetSurplus (F : Set E) = 5 ∧
        ∃ G : Face (F : Set E), G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 6 ∧
          ∃ B : Face (G : Set E), B.rank = 3 ∧ (extremePoints ℝ (B : Set E)).ncard = 5) ∨
      (charge (F : Set E) = 4 ∧ facetSurplus (F : Set E) + toricG2 (F : Set E) = 4 ∧
        ∃ J : Face (F : Set E), J.rank = 4 ∧ (extremePoints ℝ (J : Set E)).ncard = 6 ∧
          Nat.card {C : Face (J : Set E) // C.rank = 2} = 11) ∨
      (charge (F : Set E) = 5 ∧ facetSurplus (F : Set E) + toricG2 (F : Set E) = 7 ∧
        5 ≤ facetSurplus (F : Set E)) := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h5F : F.rank = 5 := by rw [hF.1, h5]
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) h5F
  have h8 := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hF
  rw [h16] at h8
  have hv : vertexSurplus (F : Set E) = 3 := by simp only [vertexSurplus]; omega
  have hu := hc.two_le_charge_of_isFullFacet hX hfull h5 h16 hF (hA F hF)
  have hnp := hpyr F hF
  obtain ⟨heq, hη⟩ := hE F h5F
  have hb : squareBound (F : Set E) = squareCost (F : Set E) := by
    simp [squareBound, hv, hu]
  rw [hb] at heq
  rcases (by omega : charge (F : Set E) = 2 ∨ 3 ≤ charge (F : Set E)) with hu2 | hu3
  · exfalso
    obtain ⟨he, hz, hg | hg⟩ := hFp.signature_of_charge_eq_two_of_eight h4 hv hu2
    · have := hc.sixty_four_le_natCard_edges_of_isFullFacet_P0 hX hfull h5 hF hv hu2
        (by omega) he hnp
      have h64 : (64 : ℤ) ≤ fv X 2 := by
        simp only [fv]
        exact_mod_cast this
      omega
    · have := (hFp.ridge_square_local_of_charge_eq_two h4 hv hnp hu2 (by omega)).2 hη
      omega
  · exact hFp.ridge_square_eq_cases h4 hv hnp hu3 (hκ F hF) hη heq.symm

/-- Step 1: at equality (E), a full facet has `u ≥ 4`. At `u = 3` it is of kind (e3), with
`(f₀, f₁, f₃) = (8, 19, 9)`; `exists_isStacking_of_saturated` makes it a realization of `F₁`, and
`le_fv_two_of_isFullFacet_stackedPrism` at `h = 1` gives `f₁(X) ≥ 64`. -/
private theorem four_le_charge_of_eq {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
    (h60 : fv X 2 ≤ 60)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hκ : ∀ F : Face X, IsFullFacet F → 0 < squareCost (F : Set E))
    (hE : ∀ F : Face X, F.rank = 5 →
      facetSurplus (F : Set E) - 1 + toricG2 (F : Set E) = squareBound (F : Set E) ∧
        η[(F : Set E)] = 0)
    {F : Face X} (hF : IsFullFacet F) : 4 ≤ charge (F : Set E) := by
  have hcases := ridge_square_cases_of_eq hX hfull hc h5 h16 h60 hA hpyr hκ hE hF
  by_contra hlt
  obtain ⟨hu, -, he⟩ : charge (F : Set E) = 3 ∧ toricG2 (F : Set E) = 0 ∧
      facetSurplus (F : Set E) = 4 := by
    rcases hcases with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    all_goals omega
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h5F : F.rank = 5 := by rw [hF.1, h5]
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) h5F
  have h8 := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hF
  rw [h16] at h8
  have h8' : (extremePoints ℝ (F : Set E)).ncard = 8 := by omega
  have h19 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 19 := by
    simp only [charge] at hu
    omega
  have h9 : Nat.card {K : Face (F : Set E) // K.rank = 4} = 9 := by
    simp only [facetSurplus] at he
    omega
  have hT := hFp.exists_isStacking_of_saturated h4 h8' h19 h9
  have := hc.le_fv_two_of_isFullFacet_stackedPrism hX hfull hF (h := 1) (by norm_num) hT
  push_cast at this
  omega

/-- Steps 2 and 3: at equality (E), with `f₄(X) ≤ 20`, a full facet is of kind (e5): `u = 5` and
`e ≥ 5`. Kind (e4p) is excluded by `false_of_pentagonal_pyramid_ridge`. At kind (e4J), the
neighbour `N` across the ridge `J` is full, and then `f₁(X) ≥ 46 + 2 (4 + 4) = 62` by Step 1 and
the two-full-`J` edge bound, or a pyramid over `J` with `v = 2`, `u = 3`, whose defect is positive
(`ridge_square_local_of_vertexSurplus_eq_two`), against (E). -/
private theorem charge_eq_five_of_eq {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
    (h20 : fv X 5 ≤ 20) (h60 : fv X 2 ≤ 60)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hκ : ∀ F : Face X, IsFullFacet F → 0 < squareCost (F : Set E))
    (hE : ∀ F : Face X, F.rank = 5 →
      facetSurplus (F : Set E) - 1 + toricG2 (F : Set E) = squareBound (F : Set E) ∧
        η[(F : Set E)] = 0)
    {F : Face X} (hF : IsFullFacet F) :
    charge (F : Set E) = 5 ∧ 5 ≤ facetSurplus (F : Set E) := by
  have h4u := four_le_charge_of_eq hX hfull hc h5 h16 h60 hA hpyr hκ hE hF
  have h5F : F.rank = 5 := by rw [hF.1, h5]
  have h8 := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hF
  rw [h16] at h8
  have h8' : (extremePoints ℝ (F : Set E)).ncard = 8 := by omega
  rcases ridge_square_cases_of_eq hX hfull hc h5 h16 h60 hA hpyr hκ hE hF with
    h | ⟨-, -, he, G, hG, hG6, B, hB, hB5⟩ | ⟨hu, -, J, hJ, hJ6, hJ11⟩ | ⟨hu, -, he⟩
  · omega
  · -- Step 2: kind (e4p)
    exfalso
    have h10 : 10 ≤ Nat.card {K : Face (F : Set E) // K.rank = 4} := by
      simp only [facetSurplus] at he
      omega
    exact hc.false_of_pentagonal_pyramid_ridge hX hfull h5 h20 h5F h8' h10 hG hG6 hB hB5
  · -- Step 3: kind (e4J), through the neighbour `N` of `F` across `J`
    exfalso
    have hJF : F.ofFace J ≤ F := J.isFaceOf.isExtreme.subset
    have hJ4 : (F.ofFace J).rank = 4 := (Face.rank_ofFace F J).trans hJ
    obtain ⟨N, ⟨hN, hJN, hNF⟩, -⟩ := CentralAt.existsUnique_ridge_neighbour hX hfull
      (by omega) hF.1 (by rw [hJ4, h5]) hJF
    have hN5 : N.rank = 5 := hN.trans h5
    rcases hc.isFullFacet_or_isPyramid_of_ridge hX hfull h5 h16 hN5 hJ4 hJN hJ6 hJ11 with
      hNf | ⟨hvN, huN, a, hpN⟩
    · have h4N := four_le_charge_of_eq hX hfull hc h5 h16 h60 hA hpyr hκ hE hNf
      have hFN : (F : Set E) ∩ N = F.ofFace J :=
        Face.coe_inter_eq_of_rank_eq_add_one hX hJF hJN (by rw [h5F, hJ4])
          (by rw [hN5, hJ4]) hNF.symm
      have := hc.forty_six_add_two_mul_le_fv_two_of_isFullFacet_of_isFullFacet hX hfull hF hNf
        h5 h16 hFN hJ4 hJ6 hJ11
      omega
    · obtain ⟨heqN, hηN⟩ := hE N hN5
      have hNp : PolytopeSet (N : Set E) := N.isFaceOf.polytopeSet hX
      have h4N : finrank ℝ (vectorSpan ℝ (N : Set E)) = 4 :=
        N.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hN5
      have hlt := (hNp.ridge_square_local_of_vertexSurplus_eq_two h4N hvN (by omega)).2
        ⟨_, a, hpN⟩ (by omega)
      have hb : squareBound (N : Set E) = squareCost (N : Set E) := by
        simp [squareBound, hvN, huN]
      omega
  · exact ⟨hu, he⟩

/-- Step 5: at equality (E), with `f₄(X) ≤ 20`, a full facet `F` forces `f₁(X) ≥ 60`. `F` has
`f₃ = e + 5 ≥ 10` facets, so complementary tetrahedra at `f₄(X) ≤ 20` gives a doubled target
pair `{F', -F'}` receiving complementary tetrahedra of `F`; `F'` is full and
`2 (f₁(F) + f₁(F')) ≤ f₁(X) + 24` (`isFullFacet_and_le_fv_two_of_tetrahedra`), with
`f₁(F) = f₁(F') = 5 + 16 = 21` by Steps 1-3. -/
private theorem sixty_le_fv_two_of_eq {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
    (h20 : fv X 5 ≤ 20) (h60 : fv X 2 ≤ 60)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hκ : ∀ F : Face X, IsFullFacet F → 0 < squareCost (F : Set E))
    (hE : ∀ F : Face X, F.rank = 5 →
      facetSurplus (F : Set E) - 1 + toricG2 (F : Set E) = squareBound (F : Set E) ∧
        η[(F : Set E)] = 0)
    {F : Face X} (hF : IsFullFacet F) : 60 ≤ fv X 2 := by
  obtain ⟨hu, he⟩ := charge_eq_five_of_eq hX hfull hc h5 h16 h20 h60 hA hpyr hκ hE hF
  have h5F : F.rank = 5 := by rw [hF.1, h5]
  have h8 := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hF
  rw [h16] at h8
  have h8' : (extremePoints ℝ (F : Set E)).ncard = 8 := by omega
  obtain ⟨M, hM, hMp, -⟩ := hc.exists_complementary_tetrahedra hX hfull h5 h5F h8'
  have hM0 : 0 < M.card := by
    have hr : (10 : ℤ) ≤ Nat.card {K : Face (F : Set E) // K.rank = 4} := by
      simp only [facetSurplus] at he
      omega
    have : (0 : ℤ) < M.card := by linarith
    exact_mod_cast this
  obtain ⟨p, hp⟩ := Finset.card_pos.1 hM0
  obtain ⟨hR, hT, ⟨G, hG, hGF, hRG, hTG⟩, hR4, hT4, -, -⟩ := hMp p hp
  obtain ⟨hGf, hedge⟩ := hc.isFullFacet_and_le_fv_two_of_tetrahedra hX hfull h5 h16 h5F hG hGF
    hR hT hR4 hT4 hRG hTG
  obtain ⟨huG, -⟩ := charge_eq_five_of_eq hX hfull hc h5 h16 h20 h60 hA hpyr hκ hE hGf
  have h8G := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hGf
  rw [h16] at h8G
  have hFu : fv (F : Set E) 2 = charge (F : Set E) +
      2 * ((extremePoints ℝ (F : Set E)).ncard : ℤ) := by
    simp only [charge, fv]
    ring
  have hGu : fv (G : Set E) 2 = charge (G : Set E) +
      2 * ((extremePoints ℝ (G : Set E)).ncard : ℤ) := by
    simp only [charge, fv]
    ring
  omega

/-! ### The theorem -/

/-- **Ridge square price** (ii), (iii): let `X` be a full-dimensional five-polytope centred at
`0`, with `f₀(X) = 16`, `f₄(X) ≤ 20` and `f₁(X) ≤ 60`, no full facet of type `Δ₃ × Δ₁` or a
pyramid, and every full facet of positive square cost. Then (ii) `X - p + G ≤ K`, and (iii) if `X`
has a full facet and `f₁(X) < 60`, then `X - p + G + 1 ≤ K`. Here `X - p + G` is the sum of
`e - 1 + g` and `K` the sum of `3 [v = 0] + [u ≥ 2] κ` over the antipodal pairs of facets. -/
theorem CentralAt.ridge_square_price {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
    (h20 : fv X 5 ≤ 20) (h60 : fv X 2 ≤ 60)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hκ : ∀ F : Face X, IsFullFacet F → 0 < squareCost (F : Set E)) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
          (Nat.card (AntipodalPairs X 5) : ℤ) +
          ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
        3 * (Nat.card {π : AntipodalPairs X 5 //
            pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
          ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
            pairLift squareCost squareCost_neg π.val ∧
      ((∃ F : Face X, IsFullFacet F) → fv X 2 < 60 →
        ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
            (Nat.card (AntipodalPairs X 5) : ℤ) +
            ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π + 1 ≤
          3 * (Nat.card {π : AntipodalPairs X 5 //
              pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
            ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
              pairLift squareCost squareCost_neg π.val) := by
  have hb := hc.ridge_square_price_bipyramids hX hfull h5 h16 h60 hA hpyr hκ
  have hη0 : (0 : ℤ) ≤ ∑ᶠ F : {F : Face X // F.rank = 5}, η[((F : Face X) : Set E)] :=
    finsum_nonneg fun _ ↦ Int.natCast_nonneg _
  refine ⟨by linarith, fun ⟨F, hF⟩ hlt60 ↦ ?_⟩
  by_contra hlt
  have hE := fun (G : Face X) (hG : G.rank = 5) ↦
    ridge_square_eq_of_le hX hfull hc h5 h16 h60 hA hpyr hκ (by omega) hG
  have := sixty_le_fv_two_of_eq hX hfull hc h5 h16 h20 h60 hA hpyr hκ hE hF
  omega

/-- Ridge square price, automatic form (b): at `f₄ ≤ 16`
`CentralAt.three_le_squareCost_of_isFullFacet` discharges `hκ`. -/
theorem CentralAt.ridge_square_price_of_fv_five_le_sixteen {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 ≤ 16) (h60 : fv X 2 ≤ 60)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
          (Nat.card (AntipodalPairs X 5) : ℤ) +
          ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
        3 * (Nat.card {π : AntipodalPairs X 5 //
            pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
          ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
            pairLift squareCost squareCost_neg π.val ∧
      ((∃ F : Face X, IsFullFacet F) → fv X 2 < 60 →
        ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
            (Nat.card (AntipodalPairs X 5) : ℤ) +
            ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π + 1 ≤
          3 * (Nat.card {π : AntipodalPairs X 5 //
              pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
            ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
              pairLift squareCost squareCost_neg π.val) :=
  hc.ridge_square_price hX hfull h5 h16 (by omega) h60 hA hpyr fun F hF ↦
    lt_of_lt_of_le (by norm_num) (hc.three_le_squareCost_of_isFullFacet hX hfull h5 h16 hm
      (by omega) hF (hA F hF) (hpyr F hF))

/-- Ridge square price, automatic form (a): at `f₄ ≤ 18` the hypothesis `hκ` is discharged by
`CentralAt.three_le_squareCost_of_isFullFacet_of_fv_five_le_eighteen`
(full facet prices (b)). -/
theorem CentralAt.ridge_square_price_of_fv_five_le_eighteen {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h18 : fv X 5 ≤ 18) (h60 : fv X 2 ≤ 60)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
          (Nat.card (AntipodalPairs X 5) : ℤ) +
          ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
        3 * (Nat.card {π : AntipodalPairs X 5 //
            pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
          ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
            pairLift squareCost squareCost_neg π.val ∧
      ((∃ F : Face X, IsFullFacet F) → fv X 2 < 60 →
        ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
            (Nat.card (AntipodalPairs X 5) : ℤ) +
            ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π + 1 ≤
          3 * (Nat.card {π : AntipodalPairs X 5 //
              pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
            ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
              pairLift squareCost squareCost_neg π.val) :=
  hc.ridge_square_price hX hfull h5 h16 (by omega) h60 hA hpyr fun F hF ↦
    lt_of_lt_of_le (by norm_num) (hc.three_le_squareCost_of_isFullFacet_of_fv_five_le_eighteen
      hX hfull h5 h16 h18 (by omega) hA hpyr hF)

end KalaiD5
