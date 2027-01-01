/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.SumBudget
public import LeanPool.KalaiD5.Endpoints.ChargedDeficitShore
public import LeanPool.KalaiD5.Endpoints.SelectedRidgePrice
public import LeanPool.KalaiD5.Endpoints.TwentyEighteenShoreLedger

/-!
# The source block of the `(20, 18)` shore

The proofs are fed by `twenty_eighteen_shore_ledger` and the budget lemma
`Finset.eq_zero_of_sum_le_one_of_sum_eq_zero` (zero deficit budget).

On a shore `X` with `f₀ = 18`, `f₄ = 20`, `x(X) = 26`, `x(X°) = 24` and no full pyramidal facet:

* `pairLift_facetSurplus_eq_pairCharge_of_twenty_eighteen`: every charged node has `e = u`;
* `exists_source_of_twenty_eighteen`: the unique source pair has a facet `F₀` of type `Δ₃ × Δ₁`
  selecting a `K₄`, and every prism neighbour of its node has `v = 2`;
* `ridgeReceivers_subset_compl_star`: a facet whose node is off `star F₀` sends no nontetrahedral
  ridge to a node of `star F₀`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- **Twenty eighteen unit defects**: on the shore of twenty eighteen one source,
every charged node has `e = u`. -/
theorem pairLift_facetSurplus_eq_pairCharge_of_twenty_eighteen [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hn : fv X 1 = 18) (hm : fv X 5 = 20) (hx : excess X = 26) (hy : excess (polar X) = 24)
    {ν : AntipodalPairs X 5} (hν : 0 < pairCharge ν) :
    pairLift facetSurplus facetSurplus_neg ν = pairCharge ν := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  obtain ⟨-, -, -, -, hkσ, hEps, hBet, -, -, -, -, -⟩ :=
    twenty_eighteen_shore_ledger hX hfull hc h5 hpyr hn hm hx hy
  obtain ⟨-, -, -, -, -, hk0, -, -, -⟩ := hc.sublevel_ledger hX hfull h5
  obtain ⟨h18, hred, h62⟩ := twenty_eighteen_shore_setup hX hfull hc h5 hn hx
  set s := Finset.univ.filter fun π : AntipodalPairs X 5 ↦ 0 < pairCharge π with hs
  have hvu : ∀ π ∈ s, 0 ≤ pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π := by
    intro π hπ
    rw [hs, Finset.mem_filter] at hπ
    induction π using Quotient.inductionOn with
    | h G =>
      rw [pairCharge_eq_pairLift, pairLift_mk] at hπ ⊢
      rw [pairLift_mk]
      have := (charged_facet_prices hX hfull hc h5 h18 h62 hred hpyr G.property hπ.2).1
      omega
  have hdef : ∀ π ∈ s, pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π = 0 →
      pairCharge π - pairLift facetSurplus facetSurplus_neg π = 0 := by
    intro π hπ hv
    rw [hs, Finset.mem_filter] at hπ
    induction π using Quotient.inductionOn with
    | h G =>
      rw [pairCharge_eq_pairLift, pairLift_mk] at hπ hv ⊢
      rw [pairLift_mk] at hv ⊢
      have := ((charged_deficit_equalities hX hfull hc h5 h18.le G.property hπ.2).1 (by omega)).1
      omega
  have hE : ∑ π ∈ s, (pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π) =
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π else 0) := by
    rw [finsum_eq_sum_of_fintype, hs, Finset.sum_filter]
  have hBt : ∑ π ∈ s, (pairLift facetSurplus facetSurplus_neg π + 1 -
        pairLift vertexSurplus vertexSurplus_neg π) =
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairLift facetSurplus facetSurplus_neg π + 1 -
          pairLift vertexSurplus vertexSurplus_neg π else 0) := by
    rw [finsum_eq_sum_of_fintype, hs, Finset.sum_filter]
  have hD : ∑ π ∈ s, (pairCharge π - pairLift facetSurplus facetSurplus_neg π) =
      ∑ π ∈ s, (pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π) -
        ∑ π ∈ s, (pairLift facetSurplus facetSurplus_neg π + 1 -
          pairLift vertexSurplus vertexSurplus_neg π) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun π _ ↦ by ring
  have hσ := (Nat.cast_nonneg _ : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs X 5 //
    pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ))
  have key := Finset.eq_zero_of_sum_le_one_of_sum_eq_zero s _ _ hvu hdef (by omega) (by omega) ν
    (by rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hν⟩)
  omega

/-- **Twenty eighteen source block**: on the shore of twenty eighteen one source,
there is exactly one source pair; a facet `F₀` of it selects a `K₄`, and every prism neighbour of
its node has `v = 2` (type `L`). -/
theorem exists_source_of_twenty_eighteen [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hn : fv X 1 = 18) (hm : fv X 5 = 20) (hx : excess X = 26) (hy : excess (polar X) = 24) :
    ∃ (F₀ : Face X) (hF₀ : F₀.rank = 5),
      CombEquiv (F₀ : Set E) (simplexModel 3 ×ˢ simplexModel 1) ∧ SelectsK4 F₀ ∧
      {π : AntipodalPairs X 5 | IsSourcePair π} =
        {Quotient.mk (antipodalSetoid X 5) ⟨F₀, hF₀⟩} ∧
      ∀ ν, IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F₀, hF₀⟩) ν →
        pairLift vertexSurplus vertexSurplus_neg ν = 2 := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  obtain ⟨hA1, -, -, hV, -, -, hBet, -, -, -, -, hu⟩ :=
    twenty_eighteen_shore_ledger hX hfull hc h5 hpyr hn hm hx hy
  obtain ⟨-, -, -, -, -, hk0, -, -, -⟩ := hc.sublevel_ledger hX hfull h5
  obtain ⟨h18, hred, h62⟩ := twenty_eighteen_shore_setup hX hfull hc h5 hn hx
  -- the unique source pair and a facet of it
  obtain ⟨π₀, hπ₀⟩ := Set.ncard_eq_one.1
    (show {π : AntipodalPairs X 5 | IsSourcePair π}.ncard = 1 by exact_mod_cast hA1)
  obtain ⟨F, hFπ, hA⟩ : IsSourcePair π₀ := by
    have : π₀ ∈ {π : AntipodalPairs X 5 | IsSourcePair π} := hπ₀ ▸ Set.mem_singleton π₀
    exact this
  have hK4 := selectsK4_of_polygonDefect_lt_six hX hfull hc h5 h18 F.property hA (by omega)
  refine ⟨F.val, F.property, hA, hK4, by rw [hπ₀, ← hFπ]; rfl, fun ν hν ↦ ?_⟩
  obtain ⟨R, G, hR, hRF, hR6, hRG, hGF,
      rfl⟩ := (isPrismAdjacent_mk_iff hX hfull hc h5 F.property ν).1 hν
  rw [pairLift_mk]
  rcases signature_of_target_of_selectsK4 hX hfull hc h5 h18 F.property hA hK4 hR hRF hR6 G.property
      hRG hGF
    (hu G.val G.property) with h | ⟨hv3, hu3, -, he4, -⟩
  · exact h.1
  · -- a target `C₈` would carry `β = e + 1 - v = 2`, against `∑ β = 1 - k - σ ≤ 1`
    exfalso
    have hnn : ∀ π : AntipodalPairs X 5, 0 ≤ (if 0 < pairCharge π then
        pairLift facetSurplus facetSurplus_neg π + 1 -
          pairLift vertexSurplus vertexSurplus_neg π else 0) := by
      intro π
      induction π using Quotient.inductionOn with
      | h H =>
        split_ifs with hH
        · rw [pairCharge_eq_pairLift, pairLift_mk] at hH
          rw [pairLift_mk, pairLift_mk]
          have := (charged_facet_prices hX hfull hc h5 h18 h62 hred hpyr H.property hH).2.1
          omega
        · exact le_rfl
    have h1 : (if 0 < pairCharge (Quotient.mk (antipodalSetoid X 5) G) then
        pairLift facetSurplus facetSurplus_neg (Quotient.mk (antipodalSetoid X 5) G) + 1 -
          pairLift vertexSurplus vertexSurplus_neg (Quotient.mk (antipodalSetoid X 5) G)
          else 0) ≤ ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairLift facetSurplus facetSurplus_neg π + 1 -
          pairLift vertexSurplus vertexSurplus_neg π else 0) :=
      single_le_finsum _ (Set.toFinite _) hnn
    have hval : (if 0 < pairCharge (Quotient.mk (antipodalSetoid X 5) G) then
        pairLift facetSurplus facetSurplus_neg (Quotient.mk (antipodalSetoid X 5) G) + 1 -
          pairLift vertexSurplus vertexSurplus_neg (Quotient.mk (antipodalSetoid X 5) G)
          else 0) = 2 := by
      simp only [pairCharge_eq_pairLift, pairLift_mk]
      split_ifs <;> omega
    have hσ := (Nat.cast_nonneg _ : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs X 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ))
    omega

/-- **Receivers off star**: if every facet has charge at most `3` and `F₀` is a source that
selects a `K₄`, no node of the star of `F₀` receives a nontetrahedral ridge of a facet `F` whose
node lies off that star. -/
theorem ridgeReceivers_subset_compl_star {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F₀ : Face X} (hF₀ : F₀.rank = 5)
    (hA : CombEquiv (F₀ : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F₀)
    (hu : ∀ G : Face X, G.rank = 5 → charge (G : Set E) ≤ 3) (F : {F : Face X // F.rank = 5})
    (hF : Quotient.mk (antipodalSetoid X 5) F ∉
      star (Quotient.mk (antipodalSetoid X 5) ⟨F₀, hF₀⟩)) :
    ridgeReceivers F.val ⊆ (star (Quotient.mk (antipodalSetoid X 5) ⟨F₀, hF₀⟩))ᶜ := by
  rintro π ⟨T, G, hT, hTF, hT5, hTG, -, rfl⟩ hπ
  exact hF (mem_star_of_selectsK4 hX hfull hc h5 h18 hF₀ hA hK4 hu G.property F.property hT hTG hTF
      hT5 hπ)

end CentralAt

end KalaiD5
