/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.EqAssembly
public import LeanPool.KalaiD5.Endpoints.TwentyEighteenBlock
public import LeanPool.KalaiD5.Endpoints.TwentyEighteenProfile

/-!
# The `(20, 18)` equality remainder is impossible

The proofs are fed by the shore ledger and the source block.

* `CentralAt.false_of_twenty_eighteen_shore`: no shore `X` with `f₀ = 18`, `f₄ = 20`, `x(X) = 26`,
  `x(X°) = 24` and no full pyramidal facet exists;
* `CentralAt.false_of_twenty_eighteen_saturated`, `CentralAt.false_of_eighteen_twenty_saturated`:
  the two saturated forms, for a residual `P`;
* `eqRow_twenty_eighteen`: `EqRow 20 18 ∧ EqRow 18 20`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- No shore `X` with `f₀ = 18`, `f₄ = 20`,
`x(X) = 26`, `x(X°) = 24` and no full pyramidal facet exists. -/
theorem false_of_twenty_eighteen_shore [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hn : fv X 1 = 18) (hm : fv X 5 = 20) (hx : excess X = 26) (hy : excess (polar X) = 24) :
    False := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  obtain ⟨-, hs11, -, -, -, -, -, hBsum, -, hZsum, ht10, hu⟩ :=
    twenty_eighteen_shore_ledger hX hfull hc h5 hpyr hn hm hx hy
  obtain ⟨F₀, hF₀, hA, hK4, hsrc, hL⟩ :=
    exists_source_of_twenty_eighteen hX hfull hc h5 hpyr hn hm hx hy
  obtain ⟨-, -, -, -, -, hk0, -, -, -⟩ := hc.sublevel_ledger hX hfull h5
  obtain ⟨h18, hred, h62⟩ := twenty_eighteen_shore_setup hX hfull hc h5 hn hx
  have hD : ∀ G : Face X, G.rank = 5 →
      ¬ CombEquiv (G : Set E) (simplexModel 2 ×ˢ simplexModel 2) := fun G hG ↦ (hred G hG).1
  -- node values are those of a facet; `u, z ≥ 0` at every node
  have hu0 : ∀ π : AntipodalPairs X 5, 0 ≤ pairCharge π := fun π ↦ Quotient.inductionOn π fun G ↦ by
    obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
    exact hG.charge_nonneg_of_finrank_eq_four h4
  have hz0 : ∀ π : AntipodalPairs X 5, 0 ≤ pairLift flagDefect flagDefect_neg π :=
    fun π ↦ Quotient.inductionOn π fun G ↦ by
      obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
      exact hG.flagDefect_nonneg h4
  set π₀ : AntipodalPairs X 5 := Quotient.mk (antipodalSetoid X 5) ⟨F₀, hF₀⟩ with hπ₀
  have hπ₀src : IsSourcePair π₀ := ⟨⟨F₀, hF₀⟩, rfl, hA⟩
  -- Step 1: the block `S(π₀)` has sums `(v, u, z) = (11, 4, 0)`
  have hh : ({ν | IsPrismAdjacent π₀ ν ∧ pairLift vertexSurplus vertexSurplus_neg ν = 3} :
      Set (AntipodalPairs X 5)).ncard = 0 :=
    (Set.ncard_eq_zero (toFinite _)).2 (Set.eq_empty_iff_forall_notMem.2 fun ν ⟨h1, h2⟩ ↦ by
      have := hL ν h1
      omega)
  obtain ⟨hbv, hbu, hbz, -, -⟩ := low_charge_block_sums hX hfull hc h5 h18 hF₀ hA hK4 hu
  rw [← hπ₀, hh] at hbv hbu hbz
  -- Step 2: the five nodes `N = S(π₀)ᶜ`, as a `Finset`
  set N : Finset (AntipodalPairs X 5) := ((star π₀)ᶜ : Set (AntipodalPairs X 5)).toFinset with hN
  have hsplit : ∀ f : AntipodalPairs X 5 → ℤ,
      ∑ᶠ π, f π = ∑ᶠ π ∈ star π₀, f π + ∑ π ∈ N, f π := fun f ↦ by
    rw [hN, ← finsum_mem_eq_toFinset_sum, ← finsum_mem_univ, ← Set.union_compl_self (star π₀),
      finsum_mem_union disjoint_compl_right (toFinite _) (toFinite _)]
  have hN5 : N.card = 5 := by
    have h1 := Set.ncard_add_ncard_compl (star π₀)
    have h2 := ncard_star hX hfull hc h5 h18 hπ₀src
    rw [hN, ← Set.ncard_eq_toFinset_card']
    omega
  have hNv : ∑ π ∈ N, pairLift vertexSurplus vertexSurplus_neg π = 11 + incidenceSurplus X := by
    have := hsplit (pairLift vertexSurplus vertexSurplus_neg)
    push_cast at hbv
    omega
  have hNu : ∑ π ∈ N, pairCharge π = 7 := by
    have := hsplit pairCharge
    have hcs : chargeSum X = ∑ᶠ π, pairCharge π := rfl
    push_cast at hbu
    omega
  have hNz : ∑ π ∈ N, pairLift flagDefect flagDefect_neg π = 3 := by
    have := hsplit (pairLift flagDefect flagDefect_neg)
    push_cast at hbz
    omega
  have hmemN : ∀ π, π ∈ N ↔ π ∉ star π₀ := fun π ↦ by
    rw [hN, Set.mem_toFinset, Set.mem_compl_iff]
  -- Step 3: a node `ν₁ ∈ N` with `v ≥ 3`
  obtain ⟨ν₁, hν₁N, hν₁v⟩ : ∃ ν ∈ N, (2 : ℤ) < pairLift vertexSurplus vertexSurplus_neg ν := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [Finset.sum_const, hN5, hNv, nsmul_eq_mul, Nat.cast_ofNat]
    omega
  -- the nodes of `N` are charged nodes or simplex nodes, and have `v ≤ u + 1`
  have hNnode : ∀ π ∈ N, (0 < pairCharge π ∨ pairLift vertexSurplus vertexSurplus_neg π = 0) ∧
      pairLift vertexSurplus vertexSurplus_neg π ≤ pairCharge π + 1 := by
    intro π hπ
    rcases node_trichotomy hX hfull hc h5 h18.le hD π with h | ⟨-, hs, -⟩ | ⟨h0, -, hv0, -⟩
    · refine ⟨Or.inl h.1, ?_⟩
      have hπu := h.1
      induction π using Quotient.inductionOn with
      | h G =>
        rw [pairCharge_eq_pairLift, pairLift_mk] at hπu ⊢
        rw [pairLift_mk]
        exact (charged_facet_prices hX hfull hc h5 h18 h62 hred hpyr G.property hπu).1
    · exfalso
      have hmem : π ∈ {π : AntipodalPairs X 5 | IsSourcePair π} := hs
      rw [hsrc] at hmem
      have hππ₀ : π = π₀ := hmem
      exact (hmemN π).1 hπ (by rw [hππ₀]; exact Set.mem_insert _ _)
    · exact ⟨Or.inr hv0, by omega⟩
  -- `ν₁` is charged, with `e = u`, `u ≥ 2` and `z ≥ 1`
  obtain ⟨F, rfl⟩ := Quotient.exists_rep ν₁
  have hcF : pairCharge (Quotient.mk (antipodalSetoid X 5) F) = charge ((F : Face X) : Set E) :=
    rfl
  have hν₁u : 0 < pairCharge (Quotient.mk (antipodalSetoid X 5) F) :=
    ((hNnode _ hν₁N).1.resolve_right (by omega))
  have he := pairLift_facetSurplus_eq_pairCharge_of_twenty_eighteen hX hfull hc h5 hpyr hn hm hx
    hy hν₁u
  have hvu := (hNnode _ hν₁N).2
  obtain ⟨hFP, h4⟩ := polytopeSet_facet hX F
  have hg := hFP.toricG2_eq_of_finrank_eq_four h4
  have hg0 := hFP.toricG2_nonneg (by rw [h4]; norm_num)
  simp only [pairCharge_eq_pairLift, pairLift_mk] at hν₁u he hvu hν₁v
  -- every other node of `N` has `z ≤ 2`
  have hzN : ∀ π ∈ N, π ≠ Quotient.mk (antipodalSetoid X 5) F →
      pairLift flagDefect flagDefect_neg π ≤ 2 := by
    intro π hπ hne
    have h1 := Finset.add_sum_erase N (pairLift flagDefect flagDefect_neg) hν₁N
    have h2 := Finset.add_sum_erase (N.erase (Quotient.mk (antipodalSetoid X 5) F))
      (pairLift flagDefect flagDefect_neg) (Finset.mem_erase.2 ⟨hne, hπ⟩)
    have h3 := Finset.sum_nonneg (s := (N.erase (Quotient.mk (antipodalSetoid X 5) F)).erase π)
      (f := pairLift flagDefect flagDefect_neg) fun i _ ↦ hz0 i
    rw [pairLift_mk] at h1
    omega
  -- Step 4: the receivers of `F` lie in `N \ {ν₁}`
  have hrec : ∀ π ∈ ridgeReceivers F.val, π ∈ N.erase (Quotient.mk (antipodalSetoid X 5) F) := by
    intro π hπ
    have h1 := ridgeReceivers_subset_compl_star hX hfull hc h5 h18 hF₀ hA hK4 hu F
      ((hmemN _).1 hν₁N) hπ
    have h2 := mk_not_mem_ridgeReceivers hfull hc h5 F
    exact Finset.mem_erase.2 ⟨fun h ↦ h2 (h ▸ hπ), (hmemN π).2 h1⟩
  have h9 : (extremePoints ℝ ((F : Face X) : Set E)).ncard ≤ 9 := by
    have := two_mul_ncard_facet_le hX hfull hc h5 F
    omega
  have hjoint := joint_ridge_moments_le_finsum_pairCharge hX hfull hc h5 F.property h9 fun π hπ ↦
    ⟨hzN π (Finset.mem_of_mem_erase (hrec π hπ)) (Finset.ne_of_mem_erase (hrec π hπ)),
      (hNnode π (Finset.mem_of_mem_erase (hrec π hπ))).2⟩
  have hsub : ∑ᶠ π ∈ ridgeReceivers F.val, pairCharge π ≤
      ∑ π ∈ N.erase (Quotient.mk (antipodalSetoid X 5) F), pairCharge π := by
    rw [finsum_mem_eq_toFinset_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun π hπ ↦ hrec π (Set.mem_toFinset.1 hπ))
      fun i _ _ ↦ hu0 i
  have hrest := Finset.add_sum_erase N pairCharge hν₁N
  have := le_max_right (3 * charge ((F : Face X) : Set E) - flagDefect ((F : Face X) : Set E))
    (2 * (charge ((F : Face X) : Set E) + vertexSurplus ((F : Face X) : Set E) -
      facetSurplus ((F : Face X) : Set E)))
  omega

/-- The row `(20, 18)`: no residual `P` with
`f₀ = 20`, `f₄ = 18`, `x(P) = 24` and `x(Q) = 26`. The shore is `Q`; `x(Q°) = 24` comes from the
ledger at `P` and at `Q`. -/
theorem false_of_twenty_eighteen_saturated [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hn : fv P 1 = 20) (hm : fv P 5 = 18) (hx : excess P = 24) (hy : excess (polar P) = 26)
    (hR : Residual P) : False := by
  have h0 := hc.core_zero hP hfull
  obtain ⟨hQ, hfQ, hcQ, h5Q, e1, -, e5⟩ := polar_shore_facts hP hfull hc h5
  have hsQ : faceCount (polar P) = faceCount P := faceCount_polar_eq hP h0
  obtain ⟨hqP, hEP, -, -, -, -, -, -, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨hqQ, hEQ, -, -, -, -, -, -, -⟩ := hcQ.sublevel_ledger hQ hfQ h5Q
  rw [hsQ] at hqQ
  exact false_of_twenty_eighteen_shore hQ hfQ hcQ h5Q (hR.dual.noFullPyramid h5Q)
    (by omega) (by omega) hy (by omega)

/-- The row `(18, 20)`: no residual `P` with `f₀ = 18`,
`f₄ = 20`, `x(P) = 26` and `x(Q) = 24`. The shore is `P`. -/
theorem false_of_eighteen_twenty_saturated [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hn : fv P 1 = 18) (hm : fv P 5 = 20) (hx : excess P = 26) (hy : excess (polar P) = 24)
    (hR : Residual P) : False :=
  false_of_twenty_eighteen_shore hP hfull hc h5 (hR.primal.noFullPyramid h5) hn hm hx hy

end CentralAt

/-- `EqRow 20 18` and `EqRow 18 20`. -/
theorem eqRow_twenty_eighteen : EqRow 20 18 ∧ EqRow 18 20 := by
  constructor
  · intro F _ _ _ P hP hfull hc h5 hR h243 hn hm
    obtain ⟨hx, hy⟩ := CentralAt.excess_eq_of_twenty_eighteen hP hfull hc h5 h243 hn hm
    exact CentralAt.false_of_twenty_eighteen_saturated hP hfull hc h5 hn hm hx hy hR
  · intro F _ _ _ P hP hfull hc h5 hR h243 hn hm
    obtain ⟨hx, hy⟩ := CentralAt.excess_eq_of_eighteen_twenty hP hfull hc h5 h243 hn hm
    exact CentralAt.false_of_eighteen_twenty_saturated hP hfull hc h5 hn hm hx hy hR

end KalaiD5
