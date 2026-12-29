/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.RowEighteenTwentyTwo
public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.Endpoints.SixteenSlack
public import LeanPool.KalaiD5.Endpoints.SixteenSlackSecond
public import LeanPool.KalaiD5.LocalGeometry.CorrectedPrice
public import LeanPool.KalaiD5.LocalGeometry.P0Antipodes
public import LeanPool.KalaiD5.Recognition.SectionFacet

/-!
# The uniform sixteen-vertex excess gap

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space with
`f₀(X) = 16`, and assume (H): no full facet of `X` is combinatorially equivalent to `Δ₃ × Δ₁`
(`hA`), and no full facet of `X` is a pyramid (`hpyr`). All quantities are in `ℤ`.

* `CentralAt.chargeSum_add_fv_five_eq_of_excess_eq_thirty_two`: if `x(X) = 32`, then
  `U_X + f₄(X) = 35`, where `U_X = chargeSum X` (C's `s = 35 - n`).
  Proof: `τ(X) = 0` and `k(X) = 0` (`toricTau_eq_zero_of_excess_eq_thirty_two`) give
  `τ(Y) = 10` for the polar `Y` (`toricTau_polar_eq_ten_of_toricTau_eq_zero`), hence
  `G_Y = τ(Y) - k(X) = 10` (`finsum_pairLift_toricG2_polar_eq_toricTau_sub`); clauses (b)
  and (d) of `flag_ledger_of_ncard_eq_sixteen` give `B_Y = 2 n - 12` and
  `4 U_X = 2 G_Y - 2 B_Y + 3 x(X)`.
* `CentralAt.pairCharge_eq_one_or_eq_four_of_excess_eq_thirty_two` (a): under (H), if
  `x(X) = 32`, every node has charge `1` or `4`. Proof: `σ = 0` and `κ = 0` at the high nodes
  (`eq_zero_of_excess_eq_thirty_two`); `v ≤ 3`; at `u = 0` `v ≤ 2u` forces a simplex node
  (`vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen`); at `u ≥ 2`
  `signature_of_squareCost_eq_zero` gives `u = 4` or the signature `P₀`, and `P₀` gives
  `f₁(X) ≥ 64` (`sixty_four_le_natCard_edges_of_isFullFacet_P0`), against `x(X) = 32`.
* `CentralAt.excess_ne_thirty_two_of_ncard_eq_sixteen` and
  `CentralAt.thirty_six_le_excess_of_ncard_eq_sixteen` (c): `U_X ≡ p (mod 3)` by (a),
  `f₄(X) = 2 p` and (b) give `3 ∣ 35`, a contradiction; then `x ≥ 32` and
  `x ≡ f₀ ≡ 0 (mod 4)` (`sublevel_ledger`) give `x ≥ 36`.
* `CentralAt.thirty_six_le_excess_of_faceCount_le` (d): without (H), if `s(X) ≤ 239`
  then `x(X) ≥ 36` (as `thirty_two_le_excess_of_faceCount_le`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

variable {X : Set E}

/-- **Sixteen gap (b)**: let `X` be a full-dimensional polytope centred at `0` in
a five-dimensional space with sixteen vertices, such that no full facet is combinatorially
equivalent to `Δ₃ × Δ₁` and no full facet is a pyramid. If `x(X) = 32`, then
`U_X + f₄(X) = 35` (C's `s = 35 - n`), where `U_X = chargeSum X`. -/
theorem chargeSum_add_fv_five_eq_of_excess_eq_thirty_two [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hx : excess X = 32) :
    chargeSum X + fv X 5 = 35 := by
  obtain ⟨hτ, hk, -⟩ := toricTau_eq_zero_of_excess_eq_thirty_two hX hfull hc h5 h16 hA hpyr hx
  have hτY := (hc.toricTau_polar_eq_ten_of_toricTau_eq_zero hX hfull h5 hτ).1
  have hG := finsum_pairLift_toricG2_polar_eq_toricTau_sub hX hfull hc h5
  obtain ⟨-, hB, -, hU⟩ := flag_ledger_of_ncard_eq_sixteen hX hfull hc h5 h16
  rw [hτY, hk] at hG
  rw [hG, hx] at hU
  rw [hk] at hB
  linarith

/-- The facet step of sixteen gap (a): under (H) and `x(X) = 32`, a facet of `X` that is not
a simplex node (`v ≠ 0`) and has `κ = 0` if `u ≥ 2` has charge `1` or `4`. -/
private theorem charge_eq_one_or_eq_four_of_excess_eq_thirty_two [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hx : excess X = 32) {F : Face X} (hF : F.rank = 5) (hσ : vertexSurplus (F : Set E) ≠ 0)
    (hκ : 2 ≤ charge (F : Set E) → squareCost (F : Set E) = 0) :
    charge (F : Set E) = 1 ∨ charge (F : Set E) = 4 := by
  obtain ⟨hFp, h4⟩ : PolytopeSet (F : Set E) ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    polytopeSet_facet hX ⟨F, hF⟩
  have hB : 2 * (extremePoints ℝ (F : Set E)).ncard ≤ 16 :=
    h16 ▸ two_mul_ncard_facet_le hX hfull hc h5 ⟨F, hF⟩
  have hv3 : vertexSurplus (F : Set E) ≤ 3 := by simp only [vertexSurplus]; omega
  have hv0 := hFp.vertexSurplus_nonneg h4
  have hu0 := hFp.charge_nonneg_of_finrank_eq_four h4
  by_cases hu : 2 ≤ charge (F : Set E)
  · have hfullF : vertexSurplus (F : Set E) = 3 → IsFullFacet F := fun hv ↦
      isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (by rw [hF, h5])
        (by simp only [vertexSurplus] at hv; omega)
    obtain ⟨hv, -, hsig⟩ := hFp.signature_of_squareCost_eq_zero h4 hv3 hu
      (fun hv R a ↦ hpyr F (hfullF hv) R a) (hκ hu)
    rcases hsig with ⟨hu2, hz, he⟩ | ⟨hu4, -⟩
    · exfalso
      have h64 := hc.sixty_four_le_natCard_edges_of_isFullFacet_P0 hX hfull h5 (hfullF hv) hv
        hu2 hz he (fun R a ↦ hpyr F (hfullF hv) R a)
      have h1 := hX.fv_one_eq_ncard_extremePoints
      simp only [excess, fv] at hx h1
      rw [h16] at h1
      omega
    · exact Or.inr hu4
  · rcases hc.vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen hX hfull h5 h16 hF with
      h | ⟨hfF, hcF⟩
    · omega
    · exact absurd hcF (hA F hfF)

/-- **Sixteen gap (a)**: in the setting of (b), if `x(X) = 32`, then every node
`{F, -F}` of `X` has charge `u = 1` (low) or `u = 4` (high). The intermediate facts `v = 3` and
`g = 0` at the high nodes are steps of the proof. -/
theorem pairCharge_eq_one_or_eq_four_of_excess_eq_thirty_two [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hx : excess X = 32) (π : AntipodalPairs X 5) :
    pairCharge π = 1 ∨ pairCharge π = 4 := by
  obtain ⟨-, hσ, hκ, -⟩ := eq_zero_of_excess_eq_thirty_two hX hfull hc h5 h16 hA hpyr hx
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have hσ' : IsEmpty {π : AntipodalPairs X 5 // pairLift vertexSurplus vertexSurplus_neg π = 0}
    := by
    rcases Nat.card_eq_zero.1 hσ with h | h
    · exact h
    · exact absurd h (not_infinite_iff_finite.2 inferInstance)
  induction π using Quotient.inductionOn with
  | h G =>
    exact charge_eq_one_or_eq_four_of_excess_eq_thirty_two hX hfull hc h5 h16 hA hpyr hx G.property
      (fun h ↦ hσ'.false ⟨Quotient.mk _ G, h⟩) fun hu ↦ hκ (Quotient.mk _ G) hu

/-- **Sixteen gap (c), the endpoint**: in the setting of (b), `x(X) ≠ 32`.
If `x(X) = 32`, then by (a) every node has charge `1` or `4`, so `U_X ≡ p (mod 3)` with `p` the
number of nodes, while `f₄(X) = 2 p` and (b) give `3 p + (U_X - p) = 35`, which is not divisible
by `3`. -/
theorem excess_ne_thirty_two_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    excess X ≠ 32 := by
  intro hx
  have hb := chargeSum_add_fv_five_eq_of_excess_eq_thirty_two hX hfull hc h5 h16 hA hpyr hx
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have h2 := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd.ge
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hdvd : (3 : ℤ) ∣ ∑ π : AntipodalPairs X 5, (pairCharge π - 1) :=
    Finset.dvd_sum fun π _ ↦ by
      rcases pairCharge_eq_one_or_eq_four_of_excess_eq_thirty_two hX hfull hc h5 h16 hA hpyr hx π
        with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← finsum_eq_sum_of_fintype] at hdvd
  have hU : chargeSum X = ∑ᶠ π : AntipodalPairs X 5, pairCharge π := rfl
  have hf5 : fv X 5 = 2 * (Nat.card (AntipodalPairs X 5) : ℤ) := by
    simp only [fv]; exact_mod_cast h2
  rw [Nat.card_eq_fintype_card] at hf5
  rw [← hU] at hdvd
  omega

/-- **Sixteen gap (c)**: in the setting of (b), `36 ≤ x(X)`, that is,
`f₁(X) ≥ 58`. By `thirty_two_le_excess_of_ncard_eq_sixteen`, `x(X) ≥ 32`; `x(X) ≠ 32` by
`excess_ne_thirty_two_of_ncard_eq_sixteen`; and `x(X) ≡ f₀(X) = 16 ≡ 0 (mod 4)`
(`CentralAt.sublevel_ledger`). -/
theorem thirty_six_le_excess_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    36 ≤ excess X := by
  have h32 := thirty_two_le_excess_of_ncard_eq_sixteen hX hfull hc h5 h16 hA hpyr
  have hne := excess_ne_thirty_two_of_ncard_eq_sixteen hX hfull hc h5 h16 hA hpyr
  have hmod := (hc.sublevel_ledger hX hfull h5).2.2.1
  have h1 := hX.fv_one_eq_ncard_extremePoints
  rw [h16] at h1
  push_cast at h1
  omega

/-- **Sixteen gap (d)** (strict form): if `f₀(X) = 16` and `s(X) ≤ 239`, then `36 ≤ x(X)`.
Neither `hA` nor `hpyr` is assumed: a full facet of type `Δ₃ × Δ₁` forces `243 ≤ s(X)`
(`two_hundred_forty_three_le_faceCount_of_combEquiv_three_one`), and the residual side facts hold
for `s(X) ≤ 239` (`residualSide_of_faceCount_le`, `ResidualSide.noFullPyramid`), as in
`thirty_two_le_excess_of_faceCount_le`. -/
theorem thirty_six_le_excess_of_faceCount_le [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h239 : faceCount X ≤ 239) : 36 ≤ excess X := by
  have hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1) := fun F hF hT ↦ by
    have := two_hundred_forty_three_le_faceCount_of_combEquiv_three_one hX hfull hc hF hT
    omega
  have hR := hc.residualSide_of_faceCount_le hX hfull h5 h239
  exact thirty_six_le_excess_of_ncard_eq_sixteen hX hfull hc h5 h16 hA
    fun F hF R a ↦ hR.noFullPyramid h5 F hF R a

end CentralAt

end KalaiD5
