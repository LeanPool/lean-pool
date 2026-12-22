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
public import LeanPool.KalaiD5.Endpoints.ShoreLocalPrices
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.Endpoints.SourceEnvelope
public import LeanPool.KalaiD5.Endpoints.SourceLedger

/-!
# The `q = 0` core of the row `(18, 18)`

A residual `P` with `s(P) = 243` and `f₀ = f₄ = 18` has `x(P) = x(P°) = 30`.

* `arith_thirty` (private): the integer core, steps (R1), (R3), (R4), (R6), (R7), (R8) at `q = 0`,
  for one orientation; `X` is the shore of smaller excess.
* `arith_thirty_symm` (private): the same core for the pair `(P, P°)` in both orientations.
* `polar_shore_thirty` (private): the polar setup of `P°`.
* `shore_thirty` (private): the per-shore facts `G_X ≥ 0`, the global price (R4) at excess below
  `42` and at most `62` edges, the source envelope (R6) and `2 t_X = 18`. Reducedness (R2') comes
  from `CentralAt.isReducedShore_of_excess_lt`; the pyramid hypothesis from
  `ResidualSide.noFullPyramid`.
* `CentralAt.excess_eq_thirty_of_eighteen_eighteen`: the lemma.

The shore helpers follow `polar_shore_eighteen` and `shore_eighteen_eighteen` of
`KalaiD5/Endpoints/RowEighteenEighteen.lean`, which stay private there, but need no bound
on `s(P)`: the facts that come from `s(X) ≤ 239` there come from `Residual P` and `x < 42` here.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- The integer core of the `(18, 18)` lemma, steps (R1), (R3), (R4), (R6), (R7), (R8) of
`StrictRow(18,18)` read at `q = 0`, for one orientation: `X` is the shore of smaller excess,
`ξ = x(X) ≤ ξ' = x(X')`, `U = U_X`, `U' = U_X'`, `B, S, G` the node sums of `X`, `A = A_X`,
`t = t_X`, `f1 = f₁(X)`, `sf = s(P)`. Each hypothesis is named after the node that supplies it. -/
private theorem arith_thirty {ξ ξ' q sf k f04 V U U' B S G A t f1 : ℤ}
    (branch_243 : sf = 243)
    (sublevel_ledger_a : 4 * q = 243 - sf)
    (sublevel_ledger_b : ξ + ξ' = 240 - 5 * 36 - 4 * q)
    (sublevel_ledger_c : (ξ - 18) % 4 = 0 ∧ (ξ' - 18) % 4 = 0)
    (sublevel_ledger_e : 0 ≤ k ∧ 2 * k = f04 - 4 * 36 + 8)
    (sublevel_ledger_g : 2 * U + 2 * U' + V + 6 * q = 378 - 9 * 36)
    (smaller_excess : ξ ≤ ξ')
    (polygonDefect_nonneg : 0 ≤ V)
    (two_mul_finsum_pairLift_vertexSurplus : 2 * B = f04 - 5 * 18)
    (two_mul_finsum_pairLift_facetSurplus : 2 * S = ξ')
    (finsum_pairLift_toricG2 : G = B - 3 * S + 2 * U')
    (finsum_pairLift_toricG2_nonneg : 0 ≤ G)
    (edges : 2 * f1 = ξ + 5 * 18)
    (natCard_eq_two_mul_natCard_antipodalPairs : 2 * t = 18)
    (global_price : ξ < 42 → f1 ≤ 62 → S + B - 2 * U - t ≤ 3 * A)
    (source_envelope_three_mul_sourcePairs : V < 3 * A → A ≤ 1) :
    ξ = 30 ∧ ξ' = 30 := by
  obtain ⟨hk0, hk⟩ := sublevel_ledger_e
  obtain ⟨hx4, hy4⟩ := sublevel_ledger_c
  -- (R1) at `q = 0`
  have hq : q = 0 := by omega
  subst hq
  -- (R2'), (R4): `X` is reduced (`ξ ≤ 30 < 42`) and has `f₁(X) ≤ 60 ≤ 62` edges
  have h3A := global_price (by omega) (by omega)
  by_cases hA : A ≤ 1
  · -- (R8) at `q = 0`
    omega
  · -- (R6), (R7) at `q = 0`
    have hVA : 3 * A ≤ V := by
      by_contra h
      have := source_envelope_three_mul_sourcePairs (by omega)
      omega
    omega

/-- The integer core of the `(18, 18)` lemma for the pair `(P, Q)`, `Q = polar P`, in both
orientations: `x = x(P)`, `y = x(Q)`, `r = U_P`, `s = U_Q`, and `B, S, G, A, t, f` with
subscripts `P` and `Q`. The shore of smaller excess plays `X` in `arith_thirty`. -/
private theorem arith_thirty_symm
    {x y q sf k f04 V r s BP BQ SP SQ GP GQ AP AQ tP tQ fP fQ : ℤ}
    (branch_243 : sf = 243)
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
    (global_price : (x < 42 → fP ≤ 62 → SP + BP - 2 * r - tP ≤ 3 * AP) ∧
      (y < 42 → fQ ≤ 62 → SQ + BQ - 2 * s - tQ ≤ 3 * AQ))
    (source_envelope_three_mul_sourcePairs : (V < 3 * AP → AP ≤ 1) ∧ (V < 3 * AQ → AQ ≤ 1)) :
    x = 30 ∧ y = 30 := by
  rcases le_total x y with hxy | hxy
  · exact arith_thirty branch_243 sublevel_ledger_a sublevel_ledger_b sublevel_ledger_c
      sublevel_ledger_e sublevel_ledger_g hxy polygonDefect_nonneg
      two_mul_finsum_pairLift_vertexSurplus.1 two_mul_finsum_pairLift_facetSurplus.1
      finsum_pairLift_toricG2.1 finsum_pairLift_toricG2_nonneg.1 edges.1
      natCard_eq_two_mul_natCard_antipodalPairs.1 global_price.1
      source_envelope_three_mul_sourcePairs.1
  · obtain ⟨h1, h2⟩ := arith_thirty branch_243 sublevel_ledger_a (by omega)
      sublevel_ledger_c.symm sublevel_ledger_e (by omega) hxy polygonDefect_nonneg
      two_mul_finsum_pairLift_vertexSurplus.2 two_mul_finsum_pairLift_facetSurplus.2
      finsum_pairLift_toricG2.2 finsum_pairLift_toricG2_nonneg.2 edges.2
      natCard_eq_two_mul_natCard_antipodalPairs.2 global_price.2
      source_envelope_three_mul_sourcePairs.2
    exact ⟨h2, h1⟩

variable [FiniteDimensional ℝ E]

/-- The polar setup: `polar P` is a full-dimensional polytope centred at `0` in a five-dimensional
space, with the face count of `P`, and rank duality gives its vertex, ridge and facet numbers. -/
private theorem polar_shore_thirty {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ FullDim (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (Module.Dual ℝ E) = 5 ∧ fv (polar P) 1 = fv P 5 ∧ fv (polar P) 2 = fv P 4 ∧
      fv (polar P) 5 = fv P 1 := by
  have h0 := hc.core_zero hP hfull
  refine ⟨hP.polytopeSet_polar h0, hP.fullDim_polar, centralAt_polar hc,
    by rw [Subspace.dual_finrank_eq, h5], ?_, ?_, ?_⟩
  · exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 4) (k := 2) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)

/-- The facts of one shore used by the `(18, 18)` lemma, for a full-dimensional polytope `X` centred
at `0` in a five-dimensional space with eighteen vertices and eighteen facets, none of
whose full facets is a pyramid: `G_X ≥ 0`, the global price `S_X + B_X - 2 U_X - t_X ≤ 3 A_X` when
`x(X) < 42` and `f₁(X) ≤ 62` (R4, with reducedness from `isReducedShore_of_excess_lt`), the source
envelope (R6), and `2 t_X = 18`. -/
private theorem shore_thirty {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : fv X 1 = 18) (hm : fv X 5 = 18)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ∧
      (excess X < 42 → fv X 2 ≤ 62 →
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
  refine ⟨hX.finsum_pairLift_toricG2_nonneg, fun h42 h62 ↦ ?_, fun hV ↦ ?_, ht'⟩
  · have hred := isReducedShore_of_excess_lt hX hfull hc h5 h18' h42
    have := global_price hX hfull hc h5 h18' h62 hred hpyr
    have hσ : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs X 5 //
        pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) := Nat.cast_nonneg _
    linarith
  · have := (source_envelope_three_mul_sourcePairs hX hfull hc h5 h18' (by omega)).2.2 hV
    exact_mod_cast this

/-- A residual full-dimensional polytope `P` centred at `0` in
a five-dimensional space with `s(P) = 243` and `f₀ = f₄ = 18` has `x(P) = x(P°) = 30`. The integer
core (R1), (R3), (R4), (R6), (R7), (R8) at `q = 0` applied to `P` and `Q = polar P`, with `X` the
shore of smaller excess; the shore facts come from `shore_thirty`. -/
theorem excess_eq_thirty_of_eighteen_eighteen {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hR : Residual P)
    (h243 : faceCount P = 243) (hn : fv P 1 = 18) (hm : fv P 5 = 18) :
    excess P = 30 ∧ excess (polar P) = 30 := by
  obtain ⟨hq, hE, hx4, hy4, -, hk0, hk, -, hslack⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨hQ, hfQ, hcQ, h5Q, e1, e2, e5⟩ := polar_shore_thirty hP hfull hc h5
  obtain ⟨hGP0, hprP, henvP, htP⟩ :=
    shore_thirty hP hfull hc h5 hn hm (hR.primal.noFullPyramid h5)
  obtain ⟨hGQ0, hprQ, henvQ, htQ⟩ :=
    shore_thirty hQ hfQ hcQ h5Q (by omega) (by omega) (hR.dual.noFullPyramid h5Q)
  have hVQ := polygonDefect_polar hP hfull hc h5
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
  exact arith_thirty_symm (x := excess P) (y := excess (polar P))
    (q := deficit P) (sf := (faceCount P : ℤ)) (k := incidenceSurplus P) (f04 := flag04 P)
    (V := polygonDefect P) (r := chargeSum P) (s := chargeSum (polar P))
    (fP := fv P 2) (fQ := fv (polar P) 2)
    (branch_243 := by exact_mod_cast h243)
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
    (source_envelope_three_mul_sourcePairs := ⟨henvP, by rw [← hVQ]; exact henvQ⟩)

end CentralAt

end KalaiD5
