/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.StressGap
public import LeanPool.KalaiD5.Endpoints.ChargedNodeSums
public import LeanPool.KalaiD5.Endpoints.IndependentSources
public import LeanPool.KalaiD5.Endpoints.LowChargeBlock
public import LeanPool.KalaiD5.Endpoints.PacketCharge
public import LeanPool.KalaiD5.Endpoints.ReducedShoreFloors
public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.Endpoints.SourceCapacity
public import LeanPool.KalaiD5.Endpoints.TwentyEighteenPrices
public import LeanPool.KalaiD5.LocalGeometry.CoreCapacityPairs

/-!
# The one-source shore ledger of the `(20, 18)` equality remainder

A shore `X` with `f₀ = 18`, `f₄ = 20`, `x(X) = 26`, `x(X°) = 24` and no full pyramidal facet has
exactly one source pair, `U_X = 11`, `U_X° = 7`, `V = 0`, and the other values listed in
`twenty_eighteen_shore_ledger`.

* `arith_twenty_eighteen_shore`: the integer core (Steps 0-8), in shore-generic letters. Each
  hypothesis is named after the node that supplies it.
* `twenty_eighteen_shore_setup`: the shore has eighteen vertices, is reduced and has `f₁ ≤ 62`.
* `twenty_eighteen_shore_ledger`: the proposition itself, the core fed with the geometric inputs.

The two rank-duality equalities `f₁(X°) = f₅(X)` and `f₂(X°) = f₄(X)` are taken directly from
`natCard_rank_polar`, so this file does not depend on the polar-shore bundle.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- The integer core of twenty eighteen one source, Steps 0-8, for the shore `X` with
`f₀ = 18`, `f₄ = 20`, `x(X) = 26`, `x(X°) = 24`: `r = U_X°`, `s = U_X`, `B, S, G` the node sums of
`v, e, g` on `X`, `τ = τ(X)`, `τ' = τ(X°)`, `A = A_X`, `σ = σ_X`, `nE = n_E(X)`, `t = t_X`, `I₁, I₃`
the first and third charged sums of charged facet prices (d), `Eps` the charged sum of `ε`. -/
theorem arith_twenty_eighteen_shore {k f04 V r s B S G τ τ' A σ nE t I₁ I₃ Eps : ℤ}
    (sublevel_ledger_e : 0 ≤ k ∧ 2 * k = f04 - 4 * 38 + 8)
    (sublevel_ledger_f : τ + τ' + V = 4 * k + 10)
    (sublevel_ledger_g : 2 * s + 2 * r + V = 378 - 9 * 38)
    (polygonDefect_nonneg : 0 ≤ V)
    (two_mul_finsum_pairLift_vertexSurplus : 2 * B = f04 - 5 * 20)
    (two_mul_finsum_pairLift_facetSurplus : 2 * S = 24)
    (finsum_pairLift_toricG2 : G = B - 3 * S + 2 * r)
    (finsum_pairLift_toricG2_eq_toricTau_sub : G = τ - k)
    (finsum_pairLift_toricG2_nonneg : 0 ≤ G)
    (natCard_eq_two_mul_natCard_antipodalPairs : 2 * t = 20)
    (simplexNodes_nonneg : 0 ≤ σ)
    (typeENodes_nonneg : 0 ≤ nE)
    (global_price : S + B - 2 * s - t + σ ≤ 3 * A)
    (facet_count_price : B - S - t + σ ≤ A)
    (packet_stress_budget : V < 6 → 4 * A + G ≤ s)
    (fourteen_le_coupling_sum : τ = 2 → 14 ≤ V + τ + τ')
    (source_matching_payment : V < 16 → 6 * A + nE ≤ V + 2 * s - r)
    (source_capacity : t ≤ 10 → 0 < A → A ≤ t - 5)
    (natCard_sourcePairs_le_two : t ≤ 10 → V < 12 → A ≤ 2)
    (low_charge_block_totals : r ≤ 7 → V < 6 → t = 5 * A → (S - 5 * A) % 3 = 0)
    (global_price_eq : I₁ = 3 * A - (S + B - 2 * s - t + σ))
    (facet_count_price_eq : I₃ = A - (B - S - t + σ))
    (finsum_charged_eps : 2 * Eps = I₁ + I₃) :
    A = 1 ∧ s = 11 ∧ r = 7 ∧ V = 0 ∧ k + σ ≤ 1 ∧ Eps = 1 - k - σ ∧ I₃ = 1 - k - σ ∧
      B = k + 22 ∧ S = 12 ∧ 2 * r - s = 3 ∧ t = 10 := by
  obtain ⟨hk0, hk⟩ := sublevel_ledger_e
  -- Step 0: the exact ledger
  have ht : t = 10 := by omega
  subst ht
  have hB : B = k + 22 := by omega
  have hS : S = 12 := by omega
  have hG : G = 2 * r + k - 14 := by omega
  have hτ : τ = 2 * r + 2 * k - 14 := by omega
  have hV : V = 36 - 2 * r - 2 * s := by omega
  -- Step 1: the second price `3A ≥ 24 + k - 2s + σ` and `A ≥ k + σ` (`∑ β ≥ 0`)
  have hP2 : 24 + k - 2 * s + σ ≤ 3 * A := by omega
  have hβ : k + σ ≤ A := by omega
  -- Step 3: `r ≤ 8`, by the packet budget, the matching payment or the capacity
  have hr8 : r ≤ 8 := by
    by_contra h
    rcases (show V < 6 ∨ (6 ≤ V ∧ V < 16) ∨ 16 ≤ V by omega) with hV6 | ⟨-, hV16⟩ | hV16
    · have := packet_stress_budget hV6
      omega
    · have := source_matching_payment hV16
      omega
    · have := source_capacity le_rfl (by omega)
      omega
  -- Step 4: `r ≠ 8`, by the packet budget and the stress gap
  have hr7 : r ≤ 7 := by
    by_contra h
    have hr : r = 8 := by omega
    rcases (show V < 6 ∨ (6 ≤ V ∧ V < 16) ∨ 16 ≤ V by omega) with hV6 | ⟨-, hV16⟩ | hV16
    · have hpk := packet_stress_budget hV6
      have := fourteen_le_coupling_sum (by omega)
      omega
    · have := source_matching_payment hV16
      omega
    · have := source_capacity le_rfl (by omega)
      omega
  -- Step 5: `r ≥ 6`
  have hr6 : 6 ≤ r := by
    by_contra h
    have hcap := source_capacity le_rfl (by omega)
    by_cases hV16 : V < 16
    · have := source_matching_payment hV16
      omega
    · omega
  -- Step 6: `V < 16` and `A ≤ 2`
  have hV16 : V < 16 := by
    by_contra h
    have := source_capacity le_rfl (by omega)
    omega
  have hpay := source_matching_payment hV16
  have hA2 : A ≤ 2 := by
    by_contra h
    have := natCard_sourcePairs_le_two le_rfl (by omega)
    omega
  -- Step 7: `A ≠ 2`: two sources cover the ten nodes at `V < 6`, and `12 = 10 + 3h` is impossible
  have hA1 : A ≤ 1 := by
    by_contra h
    have := low_charge_block_totals hr7 (by omega) (by omega)
    omega
  -- Step 8
  have hr : r = 7 := by omega
  have hs : s = 11 := by omega
  omega

/-- The setting of twenty eighteen one source: a shore `X` with `f₀ = 18` and
`x(X) = 26` has eighteen vertices, is reduced (reduced shore, as `26 < 42`) and has
`f₁(X) ≤ 62`. -/
theorem twenty_eighteen_shore_setup [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hn : fv X 1 = 18)
    (hx : excess X = 26) :
    (extremePoints ℝ X).ncard = 18 ∧ IsReducedShore X ∧ fv X 2 ≤ 62 := by
  have h18 : (extremePoints ℝ X).ncard = 18 := by
    have := hX.fv_one_eq_ncard_extremePoints
    omega
  have hx' : excess X = 2 * fv X 2 - 5 * fv X 1 := rfl
  exact ⟨h18, isReducedShore_of_excess_lt hX hfull hc h5 h18 (by omega), by omega⟩

/-- **Twenty eighteen one source**: on a shore `X` with `f₀ = 18`, `f₄ = 20`,
`x(X) = 26`, `x(X°) = 24` and no full pyramidal facet, `A_X = 1`, `U_X = 11`, `U_X° = 7`, `V = 0`,
`k + σ_X ≤ 1`, the charged sums of `ε` and `β` are `1 - k - σ_X`, `B_X = k + 22`, `S_X = 12`,
`Z_X = 3`, `t_X = 10`, and every facet has charge at most `3`. -/
theorem twenty_eighteen_shore_ledger [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hn : fv X 1 = 18) (hm : fv X 5 = 20) (hx : excess X = 26) (hy : excess (polar X) = 24) :
    ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) = 1 ∧
      chargeSum X = 11 ∧ chargeSum (polar X) = 7 ∧ polygonDefect X = 0 ∧
      incidenceSurplus X +
          (Nat.card {π : AntipodalPairs X 5 // pairLift vertexSurplus vertexSurplus_neg π = 0} :
            ℤ) ≤ 1 ∧
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
          pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π else 0) =
        1 - incidenceSurplus X -
          (Nat.card {π : AntipodalPairs X 5 // pairLift vertexSurplus vertexSurplus_neg π = 0} :
            ℤ) ∧
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
          pairLift facetSurplus facetSurplus_neg π + 1 -
            pairLift vertexSurplus vertexSurplus_neg π else 0) =
        1 - incidenceSurplus X -
          (Nat.card {π : AntipodalPairs X 5 // pairLift vertexSurplus vertexSurplus_neg π = 0} :
            ℤ) ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π =
        incidenceSurplus X + 22 ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π = 12 ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π = 3 ∧
      Nat.card (AntipodalPairs X 5) = 10 ∧
      ∀ F : Face X, F.rank = 5 → charge (F : Set E) ≤ 3 := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have h0 := hc.core_zero hX hfull
  have e1 : fv (polar X) 1 = fv X 5 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 5) (k := 1) (by omega)
  have e2 : fv (polar X) 2 = fv X 4 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 4) (k := 2) (by omega)
  obtain ⟨h18, hred, h62⟩ := twenty_eighteen_shore_setup hX hfull hc h5 hn hx
  have hx' : excess X = 2 * fv X 2 - 5 * fv X 1 := rfl
  have hy' : excess (polar X) = 2 * fv (polar X) 2 - 5 * fv (polar X) 1 := rfl
  have hD : ∀ G : Face X, G.rank = 5 →
      ¬ CombEquiv (G : Set E) (simplexModel 2 ×ˢ simplexModel 2) := fun G hG ↦ (hred G hG).1
  obtain ⟨hq, hE, -, -, -, hk0, hk, hT, hslack⟩ := hc.sublevel_ledger hX hfull h5
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have ht := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd.ge
  have ht' : fv X 5 = 2 * (Nat.card (AntipodalPairs X 5) : ℤ) := by
    change ((Nat.card {K : Face X // K.rank = 5} : ℕ) : ℤ) = _
    exact_mod_cast ht
  have hAc : Nat.card {π : AntipodalPairs X 5 // IsSourcePair π} =
      {π : AntipodalPairs X 5 | IsSourcePair π}.ncard :=
    Nat.card_coe_set_eq {π : AntipodalPairs X 5 | IsSourcePair π}
  have hB : 2 * ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π =
      flag04 X - 5 * fv X 5 := hc.two_mul_finsum_pairLift_vertexSurplus hX hfull h5
  have hS : 2 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π =
      2 * fv X 4 - 5 * fv X 5 := hc.two_mul_finsum_pairLift_facetSurplus hX hfull h5
  have hG := hc.finsum_pairLift_toricG2 hX hfull h5
  rw [← chargeSum] at hG
  have hZ : ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π =
      2 * chargeSum (polar X) - chargeSum X := hc.finsum_pairLift_flagDefect hX hfull h5
  have hV0 : 0 ≤ polygonDefect X := by
    rw [polygonDefect_eq_finsum]
    exact hX.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using h0)
  have hu3 : chargeSum (polar X) ≤ 7 → ∀ G : Face X, G.rank = 5 → charge (G : Set E) ≤ 3 :=
    fun h7 G hG ↦ by
      have h : 2 * charge (G : Set E) ≤ chargeSum (polar X) :=
        two_mul_pairLift_charge_le hX hfull hc h5 (Quotient.mk _ ⟨G, hG⟩)
      omega
  have heps : 2 * ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π else 0) =
      (∑ᶠ π : AntipodalPairs X 5, if 0 < pairCharge π then 2 * pairCharge π + 1 -
        pairLift facetSurplus facetSurplus_neg π - pairLift vertexSurplus vertexSurplus_neg π
          else 0) +
      ∑ᶠ π : AntipodalPairs X 5, if 0 < pairCharge π then pairLift facetSurplus facetSurplus_neg π +
        1 - pairLift vertexSurplus vertexSurplus_neg π else 0 := by
    simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    split_ifs <;> ring
  obtain ⟨hA1, hs, hr, hV, hkσ, hEps, hI3, hB', hS', hZ', ht10⟩ :=
    arith_twenty_eighteen_shore (k := incidenceSurplus X) (f04 := flag04 X)
      (V := polygonDefect X) (r := chargeSum (polar X)) (s := chargeSum X)
      (B := ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π)
      (S := ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π)
      (G := ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π)
      (τ := toricTau X) (τ' := toricTau (polar X))
      (A := ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ))
      (σ := (Nat.card {π : AntipodalPairs X 5 // pairLift vertexSurplus vertexSurplus_neg π = 0} :
        ℤ))
      (nE := ((typeENodes X).ncard : ℤ)) (t := (Nat.card (AntipodalPairs X 5) : ℤ))
      ⟨hk0, by omega⟩ hT (by omega) hV0 (by omega) (by omega) hG
      (finsum_pairLift_toricG2_eq_toricTau_sub hX hfull hc h5) hX.finsum_pairLift_toricG2_nonneg
      (by omega) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (global_price hX hfull hc h5 h18 h62 hred hpyr)
      (facet_count_price hX hfull hc h5 h18 h62 hred hpyr)
      (fun hV ↦ packet_stress_budget hX hfull hc h5 h18 hD hV (𝒜 := {π | IsSourcePair π})
        fun _ h ↦ h)
      (fun h ↦ by
        have := hc.fourteen_le_coupling_sum_of_toricTau_eq_two hX hfull h5 h
        rw [← polygonDefect_eq_finsum] at this
        omega)
      (fun hV ↦ source_matching_payment hX hfull hc h5 hn _ (fun _ h ↦ h) hV)
      (fun ht10 hA ↦ by
        obtain ⟨π, hπ⟩ := Set.nonempty_of_ncard_ne_zero
          (s := {π : AntipodalPairs X 5 | IsSourcePair π}) (by omega)
        have := source_capacity hX hfull hc h5 h18 (by omega) ⟨π, hπ⟩
        omega)
      (fun ht10 hV ↦ by
        have := natCard_sourcePairs_le_two hX hfull hc h5 h18 (by omega) hV
        omega)
      (fun hr7 hV ht5 ↦ by
        obtain ⟨-, -, -, he, -⟩ := low_charge_block_totals hX hfull hc h5 h18 (hu3 hr7) hV
          (𝒜 := {π | IsSourcePair π}) (fun _ h ↦ h) (by omega)
        omega)
      (global_price_eq hX hfull hc h5 h18.le hD) (facet_count_price_eq hX hfull hc h5 h18.le hD)
      heps
  exact ⟨hA1, hs, hr, hV, hkσ, hEps, hI3, hB', hS', by omega, by omega, hu3 hr.le⟩

end CentralAt

end KalaiD5
