/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.PacketRowsSix
public import LeanPool.KalaiD5.Rigidity.FacetStress

/-!
# Local and shore lemmas of the balanced `(18,18)` remainder

Notation: `mk = Quotient.mk (antipodalSetoid X 5)`, `g = pairLift toricG2 toricG2_neg` (the toric
`g₂` of a node), `Pr = simplexModel 2 ×ˢ simplexModel 1` and `Nb(π) = {ν | IsPrismAdjacent π ν}`.
`X` is a full-dimensional five-polytope centred at `0`.

* `exists_upgrade_of_budgets` (the upgrade budget): integer budgets `∑ ε = 1`,
  `∑ d = 1`, `∑ ℓ ≤ 2` with `ε, ℓ ≥ 0`, `ε = 0 → d = 0` and `ε = d = 1 → ℓ ≥ 2` concentrate on one
  member `i₀`, with `ε = d = 1`, `ℓ = 2` there and `ε = d = ℓ = 0` elsewhere.
* `CentralAt.pairLift_toricG2_le_one_of_toricTau_le_four` (the stress cap): if
  `τ(X) ≤ 4` and `G_X ≥ 3`, every node has `g ≤ 1`. Facet-stress injection
  (`PolytopeSet.finrank_stressSpace_le_finrank_negStressSpace`,
  `PolytopeSet.two_mul_toricG2_add_toricG2_le_toricTau`) with `τ(X) = 2 dim S⁻(B_X)`
  (`PolytopeSet.toricTau_eq_two_mul_finrank_negStressSpace`) gives `g ≤ 2` at every node and
  `g(ν) + g(ν') ≤ 2` for distinct nodes; a node with `g ≥ 2` would carry all of `G_X ≤ 2`.
* `CentralAt.ncard_extremePoints_ridge_le_six_of_forall_ne` (the shore ridge cap):
  the two facets through a ridge (`PolytopeSet.natCard_facets_ge_ridge`) lie in different nodes
  (`CentralAt.ridge_neighbour_ne_neg`), so one of them is not the excluded node `ν₀`.
* `CentralAt.mem_prismNeighbours_of_natCard_eq_nine` (the nine-node prism ridge): on
  nine nodes at `V = 6`, the eight nodes of `Nb(π) ∪ Nb(π')` (`CentralAt.prismNeighbours_of_source`:
  four each, and disjoint) leave one node `ν₉`. A facet `H` in `ν₉` through a `Pr`-ridge `R` has its
  neighbour `H'` across `R` (`CentralAt.existsUnique_ridge_neighbour`) in another node, hence in
  `Nb(π) ∪ Nb(π')`, and `CentralAt.mem_prismNeighbours_of_polygonDefect_eq_six` then puts the
  node of `H` there too.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Upgrade budget -/

/-- Nonnegative `ε, ℓ` with `ε = 0 → d = 0`, `ε = d = 1 → ℓ ≥ 2`,
`∑ ε = 1`, `∑ d = 1` and `∑ ℓ ≤ 2` have one member `i₀` with `ε = d = 1`, `ℓ = 2`, and
`ε = d = ℓ = 0` elsewhere. -/
theorem exists_upgrade_of_budgets {ι : Type*} (s : Finset ι) (ε d ℓ : ι → ℤ)
    (hε : ∀ i ∈ s, 0 ≤ ε i) (hℓ : ∀ i ∈ s, 0 ≤ ℓ i) (hd : ∀ i ∈ s, ε i = 0 → d i = 0)
    (hup : ∀ i ∈ s, ε i = 1 → d i = 1 → 2 ≤ ℓ i)
    (hE : ∑ i ∈ s, ε i = 1) (hD : ∑ i ∈ s, d i = 1) (hL : ∑ i ∈ s, ℓ i ≤ 2) :
    ∃ i₀ ∈ s, ε i₀ = 1 ∧ d i₀ = 1 ∧ ℓ i₀ = 2 ∧ ∑ i ∈ s, ℓ i = 2 ∧
      ∀ i ∈ s, i ≠ i₀ → ε i = 0 ∧ d i = 0 ∧ ℓ i = 0 := by
  classical
  obtain ⟨i₀, hi₀, hpos⟩ : ∃ i ∈ s, 0 < ε i := by
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    have := Finset.sum_nonpos h
    omega
  have hmem : ∀ i ∈ s.erase i₀, i ∈ s := fun i hi ↦ Finset.mem_of_mem_erase hi
  have hE' : ε i₀ + ∑ i ∈ s.erase i₀, ε i = 1 := by rw [Finset.add_sum_erase s ε hi₀]; exact hE
  have hEr : 0 ≤ ∑ i ∈ s.erase i₀, ε i := Finset.sum_nonneg fun i hi ↦ hε i (hmem i hi)
  have hε₁ : ε i₀ = 1 := by omega
  have hεr : ∀ i ∈ s.erase i₀, ε i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ hε i (hmem i hi)).1 (by omega)
  have hDr : ∑ i ∈ s.erase i₀, d i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hd i (hmem i hi) (hεr i hi)
  have hD' : d i₀ + ∑ i ∈ s.erase i₀, d i = 1 := by rw [Finset.add_sum_erase s d hi₀]; exact hD
  have hd₁ : d i₀ = 1 := by omega
  have hℓ₂ := hup i₀ hi₀ hε₁ hd₁
  have hL' : ℓ i₀ + ∑ i ∈ s.erase i₀, ℓ i ≤ 2 := by rw [Finset.add_sum_erase s ℓ hi₀]; exact hL
  have hLr0 : 0 ≤ ∑ i ∈ s.erase i₀, ℓ i := Finset.sum_nonneg fun i hi ↦ hℓ i (hmem i hi)
  have hLr : ∑ i ∈ s.erase i₀, ℓ i = 0 := by omega
  have hℓr := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ hℓ i (hmem i hi)).1 hLr
  refine ⟨i₀, hi₀, hε₁, hd₁, by omega, ?_, fun i hi hne ↦ ?_⟩
  · rw [← Finset.add_sum_erase s ℓ hi₀]
    omega
  · have hi' : i ∈ s.erase i₀ := Finset.mem_erase.2 ⟨hne, hi⟩
    exact ⟨hεr i hi', hd i hi (hεr i hi'), hℓr i hi'⟩

namespace CentralAt

/-- The two facets `H ≠ H'` through a ridge `R` of `X` lie in different nodes: `H' ≠ -H`, since
`R ≠ ∅` lies in both while `H ∩ -H = ∅` (`CentralAt.ridge_neighbour_ne_neg`). -/
private theorem mk_ne_mk_of_ridge {X : Set E} (hfull : FullDim X) (hc : CentralAt 0 X) (h5 :
    finrank ℝ E = 5)
    {H H' R : Face X} (hH : H.rank = 5) (hH' : H'.rank = 5) (hR : R.rank = 4) (hRH : R ≤ H)
    (hRH' : R ≤ H') (hne : H' ≠ H) :
    Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩ ≠ Quotient.mk (antipodalSetoid X 5) ⟨H', hH'⟩ := by
  intro h
  rcases Quotient.exact h with h' | h'
  · exact hne (SetLike.coe_set_eq.1 h')
  · exact hc.ridge_neighbour_ne_neg hfull (by omega) (by rw [hH, h5]) (by rw [hR, h5]) hRH hRH' h'

/-! ### Stress cap -/

/-- If `τ(X) ≤ 4` and `G_X ≥ 3`, every node has `g ≤ 1`. -/
theorem pairLift_toricG2_le_one_of_toricTau_le_four {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hτ : toricTau X ≤ 4)
    (hG : 3 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π)
    (ν : AntipodalPairs X 5) : pairLift toricG2 toricG2_neg ν ≤ 1 := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  obtain ⟨a, ha⟩ := ApexChoice.exists_isAntipodal hX hc (by omega)
  have hτa := hX.toricTau_eq_two_mul_finrank_negStressSpace hc hd ha
  -- one facet: `g(F) ≤ dim S(B_F) ≤ dim S⁻(B_X) = τ(X) / 2 ≤ 2`
  have hone : ∀ μ : AntipodalPairs X 5, pairLift toricG2 toricG2_neg μ ≤ 2 := fun μ ↦ by
    induction μ using Quotient.inductionOn with
    | h F =>
      rw [pairLift_mk]
      have h1 : toricG2 (F.val : Set E) ≤
          (finrank ℝ (stressSpace (twoSkeleton (F.val : Set E) (a.restrict F.val))) : ℤ) :=
        (F.val.isFaceOf.polytopeSet hX).toricG2_le_finrank_stressSpace _
      have h2 : (finrank ℝ (stressSpace (twoSkeleton (F.val : Set E) (a.restrict F.val))) : ℤ) ≤
          finrank ℝ (negStressSpace (twoSkeleton X a)) := by
        exact_mod_cast hX.finrank_stressSpace_le_finrank_negStressSpace hc (by omega) ha F.val
          (F.val.coe_ne_of_rank_eq_finrank (by rw [F.property, hd]) (by omega))
      omega
  -- two nodes: `2 (g(F) + g(G)) ≤ τ(X) ≤ 4` for `G ∉ {F, -F}`
  have htwo : ∀ μ μ' : AntipodalPairs X 5, μ ≠ μ' →
      pairLift toricG2 toricG2_neg μ + pairLift toricG2 toricG2_neg μ' ≤ 2 := fun μ μ' ↦ by
    induction μ using Quotient.inductionOn with
    | h F =>
      induction μ' using Quotient.inductionOn with
      | h G =>
        intro hne
        rw [pairLift_mk, pairLift_mk]
        have := hX.two_mul_toricG2_add_toricG2_le_toricTau hc hd ha (F := F.val) (G := G.val)
          (by rw [F.property, hd]) (by rw [G.property,
                                         hd]) (fun h ↦ hne (Quotient.sound (Or.inl h)))
          (fun h ↦ hne (Quotient.sound (Or.inr h)))
        omega
  classical
  by_contra hlt
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 5)
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ ν)] at hG
  have hrest : ∑ μ ∈ Finset.univ.erase ν, pairLift toricG2 toricG2_neg μ ≤ 0 :=
    Finset.sum_nonpos fun μ hμ ↦ by
      have := htwo ν μ (Finset.ne_of_mem_erase hμ).symm
      omega
  have := hone ν
  omega

/-! ### Shore ridge cap -/

/-- If every ridge in a facet outside the node `ν₀` has at most six
vertices, so does every ridge. -/
theorem ncard_extremePoints_ridge_le_six_of_forall_ne {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (ν₀ : AntipodalPairs X 5)
    (hcap : ∀ H : {H : Face X // H.rank = 5}, Quotient.mk (antipodalSetoid X 5) H ≠ ν₀ →
      ∀ R : Face X, R.rank = 4 → R ≤ H.val → (extremePoints ℝ (R : Set E)).ncard ≤ 6)
    {R : Face X} (hR : R.rank = 4) : (extremePoints ℝ (R : Set E)).ncard ≤ 6 := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 3 + 2 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 (hX.natCard_facets_ge_ridge hd R hR)
  have hne := mk_ne_mk_of_ridge hfull hc h5 x.property.2 y.property.2 hR x.property.1 y.property.1
    fun h ↦ hxy (Subtype.ext h.symm)
  by_cases hx : Quotient.mk (antipodalSetoid X 5) ⟨x.val, x.property.2⟩ = ν₀
  · exact hcap ⟨y.val, y.property.2⟩ (fun hy ↦ hne (hx.trans hy.symm)) R hR y.property.1
  · exact hcap ⟨x.val, x.property.2⟩ hx R hR x.property.1

/-! ### Prism ridge on nine nodes -/

/-- On nine nodes at `V = 6`, with prism-adjacent source pairs
`π, π'`, every facet with a ridge of type `Δ₂ × Δ₁` lies in a node of `Nb(π) ∪ Nb(π')`. -/
theorem mem_prismNeighbours_of_natCard_eq_nine [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) = 9)
    {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπ' : IsSourcePair π')
    (h : IsPrismAdjacent π π') (hV : polygonDefect X = 6) {H R : Face X} (hH : H.rank = 5)
    (hR : R.rank = 4) (hRH : R ≤ H)
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1)) :
    Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩ ∈
      {ν | IsPrismAdjacent π ν} ∪ {ν | IsPrismAdjacent π' ν} := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  -- `Nb(π)` and `Nb(π')` have four elements each and are disjoint
  have hnb : ∀ {ρ : AntipodalPairs X 5}, IsSourcePair ρ →
      {ν | IsPrismAdjacent ρ ν}.ncard = 4 ∧
        ∀ ν ν', IsPrismAdjacent ρ ν → IsPrismAdjacent ρ ν' → ¬ IsPrismAdjacent ν ν' := by
    rintro _ ⟨⟨F, hF⟩, rfl, hA⟩
    obtain ⟨h4, hno⟩ := prismNeighbours_of_source hX hfull hc h5 h18 hF hA
    exact ⟨by rw [← Nat.card_coe_set_eq]; exact h4, hno⟩
  have hdisj : Disjoint {ν | IsPrismAdjacent π ν} {ν | IsPrismAdjacent π' ν} :=
    Set.disjoint_left.2 fun ν h1 h2 ↦ (hnb hπ).2 π' ν h h1 h2
  -- so exactly one node lies outside `Nb(π) ∪ Nb(π')`
  have h8 := Set.ncard_union_eq hdisj
  have hcompl := Set.ncard_add_ncard_compl ({ν | IsPrismAdjacent π ν} ∪ {ν | IsPrismAdjacent π' ν})
  rw [h8, (hnb hπ).1, (hnb hπ').1, ht] at hcompl
  -- the neighbour `H'` of `H` across `R` lies in another node
  obtain ⟨H', ⟨hH'5, hRH', hH'H⟩, -⟩ :=
    existsUnique_ridge_neighbour hX hfull (by omega) (hH.trans h5.symm) (by rw [hR, h5]) hRH
  have hH' : H'.rank = 5 := hH'5.trans h5
  have hne := mk_ne_mk_of_ridge hfull hc h5 hH hH' hR hRH hRH' hH'H
  by_contra hHN
  by_cases hH'N : Quotient.mk (antipodalSetoid X 5) ⟨H', hH'⟩ ∈
      {ν | IsPrismAdjacent π ν} ∪ {ν | IsPrismAdjacent π' ν}
  · exact hHN (mem_prismNeighbours_of_polygonDefect_eq_six hX hfull hc h5 h18 hπ hπ' h hV hH'
      hH hR hRH' hRH hRP hH'N)
  · exact hne ((Set.ncard_le_one (s := ({ν | IsPrismAdjacent π ν} ∪
      {ν | IsPrismAdjacent π' ν})ᶜ) (Set.toFinite _)).1 (by omega) _ hHN _ hH'N)

end CentralAt

end KalaiD5
