/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.RowEighteenTwentyTwo
public import LeanPool.KalaiD5.LocalGeometry.ReducedPalette

/-!
# Reduced shores, the palette sum and the source excess price

Notation: `P` is a full-dimensional polytope
centred at `0` in a five-dimensional space, `Q = polar P`, `N = fv P 1 + fv P 5`,
`E = excess P + excess (polar P)`, `r = chargeSum P`, `s = chargeSum (polar P)`. For a shore `X`,
`B_X`, `S_X`, `G_X` are the sums over the antipodal facet pairs (the nodes) of `pairLift φ` with `φ`
the vertex surplus, the facet surplus and `g₂^tor`; `A_X` is the number of source pairs and
`n_E(X)` the number of type-`E` nodes. All quantities are in `ℤ`.

* `IsReducedShore`: no facet has type `D = Δ₂ × Δ₂` or one of the
  signatures `E₂ = (4, 1, 1, 2, 0)`, `H₆ = (4, 2, 6, 4, 0)`, prism core `(4, 2, 3, 3, 0)`.
* `CentralAt.palette_sum_le` (eighteen shore sums (c)): `3 S_X + B_X - 5 U_X ≤ 6 A_X - n_E(X)`
  on a reduced shore with at most `18` vertices, summing `PolytopeSet.reduced_palette` over the
  nodes.
* `CentralAt.source_excess_budget_polar`, `CentralAt.source_excess_budget`
  (source excess price (ii)): `6 A + n_E ≤ 3(E - N + 12) - 2U - 5U'` on an eighteen-vertex
  shore, without reducedness.
* `CentralAt.source_excess_price_polar`, `CentralAt.source_excess_price`
  (source excess price (i)-(iii)) on a reduced eighteen-vertex shore.

The orientation `X = Q` uses the polar forms of the pair sums; `polar (polar P)` is never
identified with `P`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Reduced shore**: a set `X` is a *reduced shore* if no face `F` of `X` of
rank `5` is combinatorially equivalent to `D = Δ₂ × Δ₂` or has one of the signatures
`E₂ = (4, 1, 1, 2, 0)`, `H₆ = (4, 2, 6, 4, 0)` or prism core `(4, 2, 3, 3, 0)`, in the order
`(v, u, z, e, g)` = (`vertexSurplus`, `charge`, `flagDefect`, `facetSurplus`, `toricG2`). This is a
property of the actual facets of `X`, with no numerical parameter. -/
def IsReducedShore (X : Set E) : Prop :=
  ∀ F : Face X, F.rank = 5 →
    ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2) ∧
    ¬ (vertexSurplus (F : Set E) = 4 ∧ charge (F : Set E) = 1 ∧ flagDefect (F : Set E) = 1 ∧
      facetSurplus (F : Set E) = 2 ∧ toricG2 (F : Set E) = 0) ∧
    ¬ (vertexSurplus (F : Set E) = 4 ∧ charge (F : Set E) = 2 ∧ flagDefect (F : Set E) = 6 ∧
      facetSurplus (F : Set E) = 4 ∧ toricG2 (F : Set E) = 0) ∧
    ¬ (vertexSurplus (F : Set E) = 4 ∧ charge (F : Set E) = 2 ∧ flagDefect (F : Set E) = 3 ∧
      facetSurplus (F : Set E) = 3 ∧ toricG2 (F : Set E) = 0)

namespace CentralAt

/-! ### The palette sum (eighteen shore sums (c)) -/

open scoped Classical in
/-- The excess price of one node of a reduced shore with at most `18` vertices:
`3 e + v - 5 u ≤ 6 [A] - [E]` (`PolytopeSet.reduced_palette` on a facet, which has at most `9`
vertices since `2 f₀(F) ≤ f₀(X)`). -/
private theorem palette_node_le {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard ≤ 18)
    (hred : IsReducedShore X) (π : AntipodalPairs X 5) :
    3 * pairLift facetSurplus facetSurplus_neg π + pairLift vertexSurplus vertexSurplus_neg π -
        5 * pairCharge π ≤
      6 * (if IsSourcePair π then 1 else 0) - (if π ∈ typeENodes X then 1 else 0) := by
  induction π using Quotient.inductionOn with
  | h G =>
    have hG : PolytopeSet (G.val : Set E) := G.val.isFaceOf.polytopeSet hX
    have h4 := G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property
    have h9 : (extremePoints ℝ (G.val : Set E)).ncard ≤ 9 := by
      have : 2 * (extremePoints ℝ (G.val : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
        two_mul_ncard_extremePoints_le_of_isFaceOf hX hc G.val.isFaceOf fun h ↦ by
        change (G.val : Set E) = X at h
        rw [h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5] at h4
        omega
      omega
    obtain ⟨hD, hE2, hH6, hPC⟩ := hred G.val G.property
    have hE : Quotient.mk _ G ∈ typeENodes X ↔
        CombEquiv (G.val : Set E) (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) :=
      (mk_mem_typeENodes_iff hX G).trans (hG.combEquiv_typeE_iff h4).symm
    change 3 * facetSurplus (G.val : Set E) + vertexSurplus (G.val : Set E) -
        5 * charge (G.val : Set E) ≤ _
    have hS := isSourcePair_mk_iff G
    rcases hG.reduced_palette h4 h9 hD hE2 hH6 hPC with ⟨hw, hA, hE'⟩ | ⟨hA, hE', hw⟩ |
        ⟨hE', hA, hw⟩ <;> split_ifs with h1 h2 h2 <;>
      first
      | omega
      | exact absurd (hS.2 hA) h1
      | exact absurd (hE.1 h2) hE'

/-- **Eighteen shore sums (c)**: on a
full-dimensional polytope `X` centred at `0` in a five-dimensional space with at most `18` vertices
that is a reduced shore, `3 S_X + B_X - 5 U_X ≤ 6 A_X - n_E(X)`, where `U_X = chargeSum X`. Every
facet has at most `9` vertices (`2 f₀(F) ≤ f₀(X)`), so `PolytopeSet.reduced_palette` gives
`3e + v - 5u ≤ 0` on it, except `= 6` at type `A` and `= -1` at type `E`; a node is a source pair
iff its facets have type `A` (`isSourcePair_mk_iff`) and a type-`E` node iff they have type `E`
(`mk_mem_typeENodes_iff`). Sum over the nodes. -/
theorem palette_sum_le {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard ≤ 18) (hred : IsReducedShore X) :
    3 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
        ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π -
        5 * chargeSum X ≤
      6 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) -
        ((typeENodes X).ncard : ℤ) := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hA : ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) =
      ∑ π : AntipodalPairs X 5, if IsSourcePair π then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hnE : ((typeENodes X).ncard : ℤ) =
      ∑ π : AntipodalPairs X 5, if π ∈ typeENodes X then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
    congr 2
    ext π
    simp
  rw [hA, hnE, chargeSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun π _ ↦ palette_node_le hX hfull hc h5 h18 hred π

/-! ### The source excess price -/

variable [FiniteDimensional ℝ E]

/-- The polar `Q = P°` is a full-dimensional polytope centred at `0` in the five-dimensional space
`Module.Dual ℝ E`, with `f₀(Q) = fv P 5`. -/
private theorem polar_shore {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ FullDim (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (Module.Dual ℝ E) = 5 ∧ ((extremePoints ℝ (polar P)).ncard : ℤ) = fv P 5 := by
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  refine ⟨hQ, hP.fullDim_polar, centralAt_polar hc, by rw [Subspace.dual_finrank_eq, h5], ?_⟩
  rw [← hQ.fv_one_eq_ncard_extremePoints]
  exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := 5) (k := 1) (by omega)

/-- **Source excess price (ii)**, shore `Q = P°`: if `f₀(Q) = fv P 5 = 18`,
then `6 A_Q + n_E(Q) ≤ 3(E - N + 12) - 2s - 5r`. From source incidence budget with all
source pairs (`CentralAt.source_incidence_budget_polar`), `12 A_Q + 2 n_E(Q) ≤ 4V + 4s - 2r`, and
`2V = 3(E - N + 12) - 4r - 4s` (`CentralAt.two_mul_polygonDefect_eq`); halve. No reducedness is
used. -/
theorem source_excess_budget_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hm : fv P 5 = 18) :
    6 * ({π : AntipodalPairs (polar P) 5 | IsSourcePair π}.ncard : ℤ) +
        ((typeENodes (polar P)).ncard : ℤ) ≤
      3 * (excess P + excess (polar P) - (fv P 1 + fv P 5) + 12) - 2 * chargeSum (polar P) -
        5 * chargeSum P := by
  have hD := source_incidence_budget_polar hP hfull hc h5 hm {π | IsSourcePair π} fun _ h ↦ h
  have hV := two_mul_polygonDefect_eq hP hfull hc h5
  omega

/-- **Source excess price (ii)**, shore `P`: if `f₀(P) = fv P 1 = 18`, then
`6 A_P + n_E(P) ≤ 3(E - N + 12) - 2r - 5s`. From `CentralAt.source_incidence_budget` with all
source pairs, `12 A_P + 2 n_E(P) ≤ 4V + 4r - 2s`, and `CentralAt.two_mul_polygonDefect_eq`; halve.
No reducedness is used. -/
theorem source_excess_budget {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 18) :
    6 * ({π : AntipodalPairs P 5 | IsSourcePair π}.ncard : ℤ) + ((typeENodes P).ncard : ℤ) ≤
      3 * (excess P + excess (polar P) - (fv P 1 + fv P 5) + 12) - 2 * chargeSum P -
        5 * chargeSum (polar P) := by
  have hD := source_incidence_budget hP hfull hc h5 hn {π | IsSourcePair π} fun _ h ↦ h
  have hV := two_mul_polygonDefect_eq hP hfull hc h5
  omega

/-- **Source excess price**, shore `Q = P°`: if `f₀(Q) = fv P 5 = 18` and `Q`
is a reduced shore, then
(i) `6 S_Q - 5s - 2r + G_Q + n_E(Q) ≤ 6 A_Q`,
(ii) `6 A_Q + n_E(Q) ≤ 3(E - N + 12) - 2s - 5r`, and
(iii) `G_Q + 2 n_E(Q) + 3(r - s) ≤ 3(E - N + 12 - 2 S_Q)`.
(i) is `palette_sum_le` on `Q` with `B_Q = G_Q + 3 S_Q - 2r`
(`CentralAt.finsum_pairLift_toricG2_polar`); (ii) is `source_excess_budget_polar`; (iii) is
(ii) minus (i). -/
theorem source_excess_price_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hm : fv P 5 = 18)
    (hred : IsReducedShore (polar P)) :
    6 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg π -
          5 * chargeSum (polar P) - 2 * chargeSum P +
          ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π +
          ((typeENodes (polar P)).ncard : ℤ) ≤
        6 * ({π : AntipodalPairs (polar P) 5 | IsSourcePair π}.ncard : ℤ) ∧
      6 * ({π : AntipodalPairs (polar P) 5 | IsSourcePair π}.ncard : ℤ) +
          ((typeENodes (polar P)).ncard : ℤ) ≤
        3 * (excess P + excess (polar P) - (fv P 1 + fv P 5) + 12) - 2 * chargeSum (polar P) -
          5 * chargeSum P ∧
      ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π +
          2 * ((typeENodes (polar P)).ncard : ℤ) + 3 * (chargeSum P - chargeSum (polar P)) ≤
        3 * (excess P + excess (polar P) - (fv P 1 + fv P 5) + 12 -
          2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg π) := by
  obtain ⟨hQ, hfQ, hcQ, h5Q, h18Q⟩ := polar_shore hP hfull hc h5
  have hpal := palette_sum_le hQ hfQ hcQ h5Q (by omega) hred
  have hbud := source_excess_budget_polar hP hfull hc h5 hm
  have hG := hc.finsum_pairLift_toricG2_polar hP hfull h5
  rw [← chargeSum] at hG
  refine ⟨by linarith, hbud, by linarith⟩

/-- **Source excess price**, shore `P`: if `f₀(P) = fv P 1 = 18` and `P` is a
reduced shore, then
(i) `6 S_P - 5r - 2s + G_P + n_E(P) ≤ 6 A_P`,
(ii) `6 A_P + n_E(P) ≤ 3(E - N + 12) - 2r - 5s`, and
(iii) `G_P + 2 n_E(P) + 3(s - r) ≤ 3(E - N + 12 - 2 S_P)`.
(i) is `palette_sum_le` on `P` with `B_P = G_P + 3 S_P - 2s` (`CentralAt.finsum_pairLift_toricG2`);
(ii) is `source_excess_budget`; (iii) is (ii) minus (i). -/
theorem source_excess_price {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 18) (hred : IsReducedShore P) :
    6 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π -
          5 * chargeSum P - 2 * chargeSum (polar P) +
          ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π +
          ((typeENodes P).ncard : ℤ) ≤
        6 * ({π : AntipodalPairs P 5 | IsSourcePair π}.ncard : ℤ) ∧
      6 * ({π : AntipodalPairs P 5 | IsSourcePair π}.ncard : ℤ) + ((typeENodes P).ncard : ℤ) ≤
        3 * (excess P + excess (polar P) - (fv P 1 + fv P 5) + 12) - 2 * chargeSum P -
          5 * chargeSum (polar P) ∧
      ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π +
          2 * ((typeENodes P).ncard : ℤ) + 3 * (chargeSum (polar P) - chargeSum P) ≤
        3 * (excess P + excess (polar P) - (fv P 1 + fv P 5) + 12 -
          2 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π) := by
  have h18 : (extremePoints ℝ P).ncard ≤ 18 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have hpal := palette_sum_le hP hfull hc h5 h18 hred
  have hbud := source_excess_budget hP hfull hc h5 hn
  have hG := hc.finsum_pairLift_toricG2 hP hfull h5
  rw [← chargeSum] at hG
  refine ⟨by linarith, hbud, by linarith⟩

end CentralAt

end KalaiD5
