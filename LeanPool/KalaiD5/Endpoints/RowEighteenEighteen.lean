/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Endpoints.Assembly
public import LeanPool.KalaiD5.Endpoints.ChargedNodeSums
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Endpoints.ReducedShoreFloors
public import LeanPool.KalaiD5.Endpoints.Residual
public import LeanPool.KalaiD5.Endpoints.RowEighteenTwentyTwo
public import LeanPool.KalaiD5.Endpoints.ShoreLocalPrices
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.Endpoints.SourceEnvelope
public import LeanPool.KalaiD5.Endpoints.SourceLedger

/-!
# The strict row `(18, 18)`

* `arith_eighteen_eighteen` (private): the integer core (R1)-(R8) for one orientation, `X` the
  shore of smaller excess and `X'` the other; each hypothesis is named after the node that
  supplies it, and the proof is a sequence of `omega` steps.
* `arith_eighteen_eighteen_symm` (private): the same core for the pair `(P, Q)` in both
  orientations, applying `arith_eighteen_eighteen` to `(P, Q)` or to `(Q, P)`.
* `shore_eighteen_eighteen` (private): the per-shore facts (R2), (R4), (R5), (R6) and `G_X ≥ 0`
  for an eighteen-vertex, eighteen-facet shore with `s ≤ 239`; applied once to `P` and once to
  `Q = polar P`.
* `strictRow_eighteen_eighteen`: the row.

`Residual P` is not used: the no-full-pyramid hypothesis of the global price comes from
`CentralAt.residualSide_of_faceCount_le` on each shore. `polar (polar P)` is never identified
with `P`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- The integer core of `StrictRow(18,18)`, steps (R1)-(R8), for one orientation: `X` is the
shore of smaller excess, `X'` the other, `N = 36`; `ξ = x(X) ≤ ξ' = x(X')`, `U = U_X`,
`U' = U_X'`, `B, S, G` and `B', S', G'` the node sums of `X` and `X'`, `A = A_X`, `t = t_X`,
`f1 = f₁(X)`, `sf = s(P)`. Each hypothesis is named after the node that supplies it. -/
private theorem arith_eighteen_eighteen {ξ ξ' q sf k f04 V U U' B B' S S' G G' A t f1 : ℤ}
    (branch_239 : sf ≤ 239)
    (sublevel_ledger_a : 4 * q = 243 - sf)
    (sublevel_ledger_b : ξ + ξ' = 240 - 5 * 36 - 4 * q)
    (sublevel_ledger_c : (ξ - 18) % 4 = 0 ∧ (ξ' - 18) % 4 = 0)
    (sublevel_ledger_e : 0 ≤ k ∧ 2 * k = f04 - 4 * 36 + 8)
    (sublevel_ledger_g : 2 * U + 2 * U' + V + 6 * q = 378 - 9 * 36)
    (smaller_excess : ξ ≤ ξ')
    (polygonDefect_nonneg : 0 ≤ V)
    (two_mul_finsum_pairLift_vertexSurplus : 2 * B = f04 - 5 * 18 ∧ 2 * B' = f04 - 5 * 18)
    (two_mul_finsum_pairLift_facetSurplus : 2 * S = ξ' ∧ 2 * S' = ξ)
    (finsum_pairLift_toricG2 : G = B - 3 * S + 2 * U' ∧ G' = B' - 3 * S' + 2 * U)
    (finsum_pairLift_toricG2_nonneg : 0 ≤ G)
    (edges : 2 * f1 = ξ + 5 * 18)
    (natCard_eq_two_mul_natCard_antipodalPairs : 2 * t = 18)
    (global_price : f1 ≤ 62 → S + B - 2 * U - t ≤ 3 * A)
    (four_mul_finsum_toricG2_le_three_mul : 4 * G' ≤ 3 * U')
    (source_envelope_three_mul_sourcePairs : V < 3 * A → A ≤ 1) : False := by
  obtain ⟨hk0, hk⟩ := sublevel_ledger_e
  obtain ⟨hx4, hy4⟩ := sublevel_ledger_c
  obtain ⟨hB, hB'⟩ := two_mul_finsum_pairLift_vertexSurplus
  obtain ⟨hS, hS'⟩ := two_mul_finsum_pairLift_facetSurplus
  obtain ⟨hG, hG'⟩ := finsum_pairLift_toricG2
  -- (R1)
  have hq : 1 ≤ q := by omega
  have hξ : ξ ≤ 30 - 2 * q := by omega
  -- (R2), (R3)
  have hBk : B = k + 23 ∧ B' = k + 23 := by omega
  have ht : t = 9 := by omega
  have hV : V = 54 - 6 * q - 2 * U - 2 * U' := by omega
  -- (R4)
  have h3A : S + k + 14 - 2 * U ≤ 3 * A := by
    have := global_price (by omega)
    omega
  -- (R7)
  have hA : A ≤ 1 := by
    by_contra hA2
    have hVA : 3 * A ≤ V := by
      by_contra h
      have := source_envelope_three_mul_sourcePairs (by omega)
      omega
    have h4U' : 4 * U' ≤ 80 - 12 * q - ξ' - 2 * k := by omega
    have h4ξ' : 4 * ξ' ≤ 126 - 12 * q := by omega
    omega
  -- (R8)
  have h4U : ξ' + 22 + 2 * k ≤ 4 * U := by omega
  have h4ξ' : 4 * ξ' ≤ 132 - 12 * q := by omega
  have hcases : (q = 1 ∧ ξ = 26 ∧ ξ' = 30) ∨ (q = 2 ∧ ξ = 26 ∧ ξ' = 26) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

/-- The integer core of `StrictRow(18,18)` for the pair `(P, Q)`, `Q = polar P`, in both
orientations: `x = x(P)`, `y = x(Q)`, `r = U_P`, `s = U_Q`, and `B, S, G, A, t, f1` with subscripts
`P` and `Q`. The shore of smaller excess plays `X` in `arith_eighteen_eighteen`. -/
private theorem arith_eighteen_eighteen_symm
    {x y q sf k f04 V r s BP BQ SP SQ GP GQ AP AQ tP tQ fP fQ : ℤ}
    (branch_239 : sf ≤ 239)
    (sublevel_ledger_a : 4 * q = 243 - sf)
    (sublevel_ledger_b : x + y = 240 - 5 * 36 - 4 * q)
    (sublevel_ledger_c : (x - 18) % 4 = 0 ∧ (y - 18) % 4 = 0)
    (sublevel_ledger_e : 0 ≤ k ∧ 2 * k = f04 - 4 * 36 + 8)
    (sublevel_ledger_g : 2 * r + 2 * s + V + 6 * q = 378 - 9 * 36)
    (polygonDefect_nonneg : 0 ≤ V)
    (two_mul_finsum_pairLift_vertexSurplus : 2 * BP = f04 - 5 * 18 ∧ 2 * BQ = f04 - 5 * 18)
    (two_mul_finsum_pairLift_facetSurplus : 2 * SP = y ∧ 2 * SQ = x)
    (finsum_pairLift_toricG2 : GP = BP - 3 * SP + 2 * s ∧ GQ = BQ - 3 * SQ + 2 * r)
    (finsum_pairLift_toricG2_nonneg : 0 ≤ GP ∧ 0 ≤ GQ)
    (edges : 2 * fP = x + 5 * 18 ∧ 2 * fQ = y + 5 * 18)
    (natCard_eq_two_mul_natCard_antipodalPairs : 2 * tP = 18 ∧ 2 * tQ = 18)
    (global_price : (fP ≤ 62 → SP + BP - 2 * r - tP ≤ 3 * AP) ∧
      (fQ ≤ 62 → SQ + BQ - 2 * s - tQ ≤ 3 * AQ))
    (four_mul_finsum_toricG2_le_three_mul : 4 * GP ≤ 3 * r ∧ 4 * GQ ≤ 3 * s)
    (source_envelope_three_mul_sourcePairs : (V < 3 * AP → AP ≤ 1) ∧ (V < 3 * AQ → AQ ≤ 1)) :
    False := by
  rcases le_total x y with hxy | hxy
  · exact arith_eighteen_eighteen branch_239 sublevel_ledger_a sublevel_ledger_b
      sublevel_ledger_c sublevel_ledger_e sublevel_ledger_g hxy polygonDefect_nonneg
      two_mul_finsum_pairLift_vertexSurplus two_mul_finsum_pairLift_facetSurplus
      finsum_pairLift_toricG2 finsum_pairLift_toricG2_nonneg.1 edges.1
      natCard_eq_two_mul_natCard_antipodalPairs.1 global_price.1
      four_mul_finsum_toricG2_le_three_mul.2 source_envelope_three_mul_sourcePairs.1
  · exact arith_eighteen_eighteen branch_239 sublevel_ledger_a (by omega)
      sublevel_ledger_c.symm sublevel_ledger_e (by omega) hxy polygonDefect_nonneg
      two_mul_finsum_pairLift_vertexSurplus.symm two_mul_finsum_pairLift_facetSurplus.symm
      finsum_pairLift_toricG2.symm finsum_pairLift_toricG2_nonneg.2 edges.2
      natCard_eq_two_mul_natCard_antipodalPairs.2 global_price.2
      four_mul_finsum_toricG2_le_three_mul.1 source_envelope_three_mul_sourcePairs.2

variable [FiniteDimensional ℝ E]

/-- The polar setup: `polar P` is a full-dimensional polytope centred at `0` in a five-dimensional
space, with the face count of `P`, and rank duality gives its vertex, ridge and facet numbers. -/
private theorem polar_shore_eighteen {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ FullDim (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (Module.Dual ℝ E) = 5 ∧ faceCount (polar P) = faceCount P ∧
      fv (polar P) 1 = fv P 5 ∧ fv (polar P) 2 = fv P 4 ∧ fv (polar P) 5 = fv P 1 := by
  have h0 := hc.core_zero hP hfull
  refine ⟨hP.polytopeSet_polar h0, hP.fullDim_polar, centralAt_polar hc,
    by rw [Subspace.dual_finrank_eq, h5], faceCount_polar_eq hP h0, ?_, ?_, ?_⟩
  · exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 4) (k := 2) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)

/-- The facts of one shore used by `StrictRow(18,18)`, for a full-dimensional polytope `X`
centred at `0` in a five-dimensional space with eighteen vertices, eighteen facets and
`s(X) ≤ 239`: `G_X ≥ 0` (`PolytopeSet.finsum_pairLift_toricG2_nonneg`), the summed stress price
`4 G_X ≤ 3 U_X` (R5), the global price `S_X + B_X - 2 U_X - t_X ≤ 3 A_X` when `f₁(X) ≤ 62` (R4),
the source envelope (R6), and `2 t_X = 18`. Reducedness (R2) and the absence of type `D` and of
full pyramidal facets come from `s(X) ≤ 239`. -/
private theorem shore_eighteen_eighteen {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : fv X 1 = 18) (hm : fv X 5 = 18)
    (h239 : faceCount X ≤ 239) :
    0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ∧
      4 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤ 3 * chargeSum X ∧
      (fv X 2 ≤ 62 →
        ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
          ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π -
          2 * chargeSum X - (Nat.card (AntipodalPairs X 5) : ℤ) ≤
        3 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ)) ∧
      (polygonDefect X < 3 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) →
        ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) ≤ 1) ∧
      2 * (Nat.card (AntipodalPairs X 5) : ℤ) = 18 := by
  have h18' : (extremePoints ℝ X).ncard = 18 := by
    have := hX.fv_one_eq_ncard_extremePoints
    omega
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have ht := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd.ge
  have ht' : 2 * (Nat.card (AntipodalPairs X 5) : ℤ) = 18 := by
    have : fv X 5 = ((Nat.card {K : Face X // K.rank = 5} : ℕ) : ℤ) := rfl
    rw [ht] at this
    push_cast at this
    omega
  have hred := isReducedShore_of_faceCount_le hX hfull hc h5 h18' h239
  have hRX := hc.residualSide_of_faceCount_le hX hfull h5 h239
  refine ⟨hX.finsum_pairLift_toricG2_nonneg, ?_, fun h62 ↦ ?_, fun hV ↦ ?_, ht'⟩
  · refine four_mul_finsum_toricG2_le_three_mul hX hfull hc h5 h18'.le fun F hF hD ↦ ?_
    have := two_hundred_sixty_seven_le_faceCount_of_typeD hX hfull hc h5 h18' hF hD
    omega
  · have := global_price hX hfull hc h5 h18' h62 hred fun F hF R a ↦
      hRX.noFullPyramid h5 F hF R a
    have hσ : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs X 5 //
        pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) := Nat.cast_nonneg _
    linarith
  · have := (source_envelope_three_mul_sourcePairs hX hfull hc h5 h18' (by omega)).2.2 hV
    exact_mod_cast this

end CentralAt

/-- **`StrictRow 18 18`**:
no residual centred five-polytope with `s(P) ≤ 239` has eighteen vertices and eighteen facets.
The integer core (R1)-(R8) applied to `P` and `Q = polar P`, with `X` the shore of smaller
excess. -/
theorem strictRow_eighteen_eighteen : StrictRow 18 18 := by
  intro F _ _ _ P hP hfull hc h5 _ hs hn hm
  obtain ⟨hq, hE, hx4, hy4, -, hk0, hk, -, hslack⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨hQ, hfQ, hcQ, h5Q, hsQ, e1, e2, e5⟩ := CentralAt.polar_shore_eighteen hP hfull hc h5
  obtain ⟨hGP0, hstP, hprP, henvP, htP⟩ :=
    CentralAt.shore_eighteen_eighteen hP hfull hc h5 hn hm hs
  obtain ⟨hGQ0, hstQ, hprQ, henvQ, htQ⟩ :=
    CentralAt.shore_eighteen_eighteen hQ hfQ hcQ h5Q (by omega) (by omega) (by omega)
  have hVQ := CentralAt.polygonDefect_polar hP hfull hc h5
  have hBP : 2 * ∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π =
      flag04 P - 5 * fv P 5 := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  have hBQ : 2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg π =
      flag04 P - 5 * fv P 1 := hc.two_mul_finsum_pairLift_vertexSurplus_polar hP hfull h5
  have hSP : 2 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π =
      2 * fv P 4 - 5 * fv P 5 := hc.two_mul_finsum_pairLift_facetSurplus hP hfull h5
  have hSQ : 2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg π =
      excess P := hc.two_mul_finsum_pairLift_facetSurplus_polar hP hfull h5
  have hGP := hc.finsum_pairLift_toricG2 hP hfull h5
  have hGQ := hc.finsum_pairLift_toricG2_polar hP hfull h5
  rw [← chargeSum] at hGP hGQ
  have hx : excess P = 2 * fv P 2 - 5 * fv P 1 := rfl
  have hy : excess (polar P) = 2 * fv (polar P) 2 - 5 * fv (polar P) 1 := rfl
  exact CentralAt.arith_eighteen_eighteen_symm (x := excess P) (y := excess (polar P))
    (q := deficit P) (sf := (faceCount P : ℤ)) (k := incidenceSurplus P) (f04 := flag04 P)
    (V := polygonDefect P) (r := chargeSum P) (s := chargeSum (polar P))
    (fP := fv P 2) (fQ := fv (polar P) 2)
    (branch_239 := by exact_mod_cast hs)
    (sublevel_ledger_a := hq)
    (sublevel_ledger_b := by omega)
    (sublevel_ledger_c := ⟨by omega, by omega⟩)
    (sublevel_ledger_e := ⟨hk0, by omega⟩)
    (sublevel_ledger_g := by omega)
    (polygonDefect_nonneg := by
      rw [polygonDefect_eq_finsum]
      exact hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull))
    (two_mul_finsum_pairLift_vertexSurplus := ⟨by omega, by omega⟩)
    (two_mul_finsum_pairLift_facetSurplus := ⟨by omega, hSQ⟩)
    (finsum_pairLift_toricG2 := ⟨hGP, hGQ⟩)
    (finsum_pairLift_toricG2_nonneg := ⟨hGP0, hGQ0⟩)
    (edges := ⟨by omega, by omega⟩)
    (natCard_eq_two_mul_natCard_antipodalPairs := ⟨htP, htQ⟩)
    (global_price := ⟨hprP, hprQ⟩)
    (four_mul_finsum_toricG2_le_three_mul := ⟨hstP, hstQ⟩)
    (source_envelope_three_mul_sourcePairs := ⟨henvP, by rw [← hVQ]; exact henvQ⟩)

end KalaiD5
