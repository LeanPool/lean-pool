/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.BalancedShoreLedger
public import LeanPool.KalaiD5.Endpoints.BalancedShoreNodes
public import LeanPool.KalaiD5.Endpoints.ChargedDeficitShore
public import LeanPool.KalaiD5.Endpoints.PacketRows
public import LeanPool.KalaiD5.LocalGeometry.NegativeMomentPrism
public import LeanPool.KalaiD5.LocalGeometry.SmallFullWeight
public import LeanPool.KalaiD5.LocalGeometry.VertexCharge

/-!
# The balanced eighteen-vertex shore is impossible

Notation: for a node (antipodal facet pair) `ν`, `u, v, e, g` are `pairCharge ν` and the
`pairLift` of `vertexSurplus`, `facetSurplus`, `toricG2`; on a charged node (`u > 0`)
`ε = u + 1 - v`, `d = e - u` and `ℓ = u - 1 - g`. `Pr = simplexModel 2 ×ˢ simplexModel 1` and
`Nb(π) = {ν | IsPrismAdjacent π ν}`.

* `facet_ridge_le_six` (private, Step 4 at one facet): every ridge of `X` in a facet `H` with
  seven vertices, or with eight vertices and `u ≠ e` or `g ≠ 0`, has at most six vertices. At seven,
  a proper face has fewer vertices (`PolytopeSet.ncard_extremePoints_facet_lt`); at eight, `H` is
  not a pyramid (`IsPyramid.charge_eq_facetSurplus`, `IsPyramid.toricG2_eq_zero`) and
  `PolytopeSet.ncard_extremePoints_facet_le_six` applies. Ridges move between `Face H` and `Face X`
  by `Face.ofFace` and `Face.exists_ofFace_eq`.
* `exists_prism_ridge_of_facet` (private, Step 5 at one facet): if every ridge of `X` has at most
  six vertices and `2u < v + e + g` at `H`, then `H` contains a ridge of `X` of type `Pr`
  (`PolytopeSet.exists_prism_facet_of_two_mul_charge_lt`).
* `charged_node_facts` (private): the node prices of a charged node,
  `CentralAt.charged_facet_prices` (b) and `CentralAt.charged_deficit_equalities` (c), with
  `g ≥ 0`.
* `false_of_eighteen_eighteen_shore`: the theorem. The ledger is `CentralAt.balanced_shore_ledger`;
  Step 1 is `CentralAt.pairLift_toricG2_le_one_of_toricTau_le_four`; Step 2 is
  `exists_upgrade_of_budgets` on `Finset.univ.filter (0 < pairCharge ·)`, giving the upgrade `ν₀`
  and `A_X = 2`, `V = 6`; Step 3 is `CentralAt.isPrismAdjacent_of_natCard_le_nine`; Step 4 is
  `CentralAt.ncard_extremePoints_ridge_le_six_of_forall_ne` with `CentralAt.node_trichotomy`;
  Steps 5 and 6 use `CentralAt.prismNeighbours_of_source`, `IsPrismAdjacent.symm` and
  `CentralAt.mem_prismNeighbours_of_natCard_eq_nine` at a node `ν₉ ∉ Nb(π) ∪ Nb(π')`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-! ### Step 4 and Step 5 at one facet -/

/-- Step 4 at one facet: every ridge `R ≤ H` of `X` has at most six vertices if the facet `H` has
seven vertices, or eight vertices and `u ≠ e` or `g ≠ 0` (then `H` is not a pyramid,
by the vertex-charge lemma, and the eight-vertex ridge-moment lemma applies). -/
private theorem facet_ridge_le_six {X : Set E} (hX : PolytopeSet X) {H : Face X}
    (hH : H.rank = 5)
    (h78 : (extremePoints ℝ (H : Set E)).ncard = 7 ∨
      ((extremePoints ℝ (H : Set E)).ncard = 8 ∧
        (charge (H : Set E) ≠ facetSurplus (H : Set E) ∨ toricG2 (H : Set E) ≠ 0)))
    {R : Face X} (hR : R.rank = 4) (hRH : R ≤ H) : (extremePoints ℝ (R : Set E)).ncard ≤ 6 := by
  have hHP : PolytopeSet (H : Set E) := H.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (H : Set E)) = 4 :=
    H.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hH
  obtain ⟨R', rfl⟩ := Face.exists_ofFace_eq H R hRH
  rw [Face.rank_ofFace] at hR
  rw [Face.coe_ofFace]
  rcases h78 with h7 | ⟨h8, hne⟩
  · have := hHP.ncard_extremePoints_facet_lt h4 hR
    omega
  · refine hHP.ncard_extremePoints_facet_le_six h4 h8 (fun S a hS ↦ ?_) hR
    rcases hne with hne | hne
    · exact hne (hS.charge_eq_facetSurplus h4)
    · exact hne (hS.toricG2_eq_zero h4)

/-- Step 5 at one facet: if every ridge of `X` has at most six vertices and `2u < v + e + g` at
the facet `H`, then some ridge `R ≤ H` of `X` has type `Δ₂ × Δ₁`
(a prism ridge for negative moment, moved from `Face H` to `Face X`). -/
private theorem exists_prism_ridge_of_facet {X : Set E} (hX : PolytopeSet X) {H : Face X}
    (hH : H.rank = 5)
    (hcap : ∀ R : Face X, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard ≤ 6)
    (hneg : 2 * charge (H : Set E) <
      vertexSurplus (H : Set E) + facetSurplus (H : Set E) + toricG2 (H : Set E)) :
    ∃ R : Face X, R.rank = 4 ∧ R ≤ H ∧
      CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1) := by
  have hHP : PolytopeSet (H : Set E) := H.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (H : Set E)) = 4 :=
    H.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hH
  obtain ⟨R, hR, hRP⟩ := hHP.exists_prism_facet_of_two_mul_charge_lt h4
    (fun R hR ↦ hcap (H.ofFace R) (by rw [Face.rank_ofFace]; exact hR)) hneg
  exact ⟨H.ofFace R, hR, R.isFaceOf.isExtreme.subset, hRP⟩

/-! ### The prices of a charged node -/

variable [FiniteDimensional ℝ E]

/-- The prices of a charged node `ν` of the shore (the charged facet prices, the
charged-deficit equalities, and `g ≥ 0`): `v ≤ u + 1`, `0 ≤ g ≤ u - 1`; if `v = u + 1`
then `e = u`, and `ℓ = 0` only at `(u, g) ∈ {(1, 0), (2, 1)}`; if `v = u`, `e = u + 1` and
`g ≤ 1`, then `ℓ ≥ 2`. -/
private theorem charged_node_facts {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (h62 : fv X 2 ≤ 62) (hred : IsReducedShore X)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (ν : AntipodalPairs X 5) (hu : 0 < pairCharge ν) :
    pairLift vertexSurplus vertexSurplus_neg ν ≤ pairCharge ν + 1 ∧
      0 ≤ pairLift toricG2 toricG2_neg ν ∧
      pairLift toricG2 toricG2_neg ν ≤ pairCharge ν - 1 ∧
      (pairLift vertexSurplus vertexSurplus_neg ν = pairCharge ν + 1 →
        pairLift facetSurplus facetSurplus_neg ν = pairCharge ν ∧
          (pairCharge ν - 1 - pairLift toricG2 toricG2_neg ν = 0 →
            (pairCharge ν = 1 ∧ pairLift toricG2 toricG2_neg ν = 0) ∨
              (pairCharge ν = 2 ∧ pairLift toricG2 toricG2_neg ν = 1))) ∧
      (pairLift vertexSurplus vertexSurplus_neg ν = pairCharge ν →
        pairLift facetSurplus facetSurplus_neg ν = pairCharge ν + 1 →
          pairLift toricG2 toricG2_neg ν ≤ 1 →
            2 ≤ pairCharge ν - 1 - pairLift toricG2 toricG2_neg ν) := by
  induction ν using Quotient.inductionOn with
  | h F =>
    rw [pairCharge_eq_pairLift, pairLift_mk] at hu
    simp only [pairCharge_eq_pairLift, pairLift_mk]
    obtain ⟨hv, -, hg, -⟩ := charged_facet_prices hX hfull hc h5 h18 h62 hred hpyr F.property hu
    obtain ⟨ha, hb⟩ := charged_deficit_equalities hX hfull hc h5 h18.le F.property hu
    obtain ⟨hFP, h4⟩ := polytopeSet_facet hX F
    exact ⟨hv, hFP.toricG2_nonneg (by omega), hg, fun h ↦ ⟨(ha h).1, (ha h).2.2.1⟩,
      fun h he hg1 ↦ (hb h).2 he hg1⟩

/-! ### The balanced shore is impossible -/

/-- No shore `X` with `f₀ = f₄ = 18`, `x(X) = x(X°) = 30`, no
full pyramidal facet and `U_X ≤ U_X°` exists. -/
theorem false_of_eighteen_eighteen_shore {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hn : fv X 1 = 18) (hm : fv X 5 = 18) (hx : excess X = 30) (hy : excess (polar X) = 30)
    (hrs : chargeSum X ≤ chargeSum (polar X)) : False := by
  -- the ledger
  obtain ⟨hA, hσ, hV, hτ, hG, hEps, hDd, hL⟩ :=
    balanced_shore_ledger hX hfull hc h5 hpyr hn hm hx hy hrs
  have h18 : (extremePoints ℝ X).ncard = 18 := by
    have := hX.fv_one_eq_ncard_extremePoints
    omega
  have h62 : fv X 2 ≤ 62 := by
    have : excess X = 2 * fv X 2 - 5 * fv X 1 := rfl
    omega
  have hred : IsReducedShore X := isReducedShore_of_excess_lt hX hfull hc h5 h18 (by omega)
  have hD : ∀ F : Face X, F.rank = 5 →
      ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2) := fun F hF ↦ (hred F hF).1
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have ht9 : Nat.card (AntipodalPairs X 5) = 9 := by
    have ht := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd.ge
    have : fv X 5 = ((Nat.card {K : Face X // K.rank = 5} : ℕ) : ℤ) := rfl
    rw [ht] at this
    push_cast at this
    omega
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  -- no node has `v = 0`
  have hv0 : ∀ ν : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg ν ≠ 0 :=
    fun ν h ↦ by
      have : Nonempty {π : AntipodalPairs X 5 //
          pairLift vertexSurplus vertexSurplus_neg π = 0} := ⟨⟨ν, h⟩⟩
      have := Nat.card_pos (α := {π : AntipodalPairs X 5 //
          pairLift vertexSurplus vertexSurplus_neg π = 0})
      omega
  have hfacts := charged_node_facts hX hfull hc h5 h18 h62 hred hpyr
  -- Step 1: the stress cap
  have hg1 : ∀ ν : AntipodalPairs X 5, pairLift toricG2 toricG2_neg ν ≤ 1 :=
    pairLift_toricG2_le_one_of_toricTau_le_four hX hfull hc h5 (by omega) (by omega)
  -- Step 2: one upgrade
  set s := Finset.univ.filter (fun π : AntipodalPairs X 5 ↦ 0 < pairCharge π)
  have hsum : ∀ f : AntipodalPairs X 5 → ℤ,
      ∑ᶠ π, (if 0 < pairCharge π then f π else 0) = ∑ π ∈ s, f π := fun f ↦ by
    rw [finsum_eq_sum_of_fintype, Finset.sum_filter]
  have hmem : ∀ π ∈ s, 0 < pairCharge π := fun π hπ ↦ (Finset.mem_filter.1 hπ).2
  have hmem' : ∀ π, 0 < pairCharge π → π ∈ s := fun π hπ ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hπ⟩
  obtain ⟨ν₀, -, hε₀, hd₀, -, hLs, hrest⟩ := exists_upgrade_of_budgets s
    (fun π ↦ pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π)
    (fun π ↦ pairLift facetSurplus facetSurplus_neg π - pairCharge π)
    (fun π ↦ pairCharge π - 1 - pairLift toricG2 toricG2_neg π)
    (fun π hπ ↦ by have := (hfacts π (hmem π hπ)).1; omega)
    (fun π hπ ↦ by have := (hfacts π (hmem π hπ)).2.2.1; omega)
    (fun π hπ h ↦ by
      have := ((hfacts π (hmem π hπ)).2.2.2.1 (by omega)).1
      omega)
    (fun π hπ h h' ↦ by
      have := (hfacts π (hmem π hπ)).2.2.2.2 (by omega) (by omega) (hg1 π)
      omega)
    ((hsum _).symm.trans hEps) ((hsum _).symm.trans hDd)
    (by rw [← hsum]; rcases hA with h | h <;> omega)
  have hA2 : ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) = 2 := by
    rw [← hsum] at hLs
    omega
  have hV6 : polygonDefect X = 6 := by omega
  -- Step 3: the two sources are prism-adjacent
  obtain ⟨π, π', hne, hππ'⟩ := Set.ncard_eq_two.1 (show
    {π : AntipodalPairs X 5 | IsSourcePair π}.ncard = 2 by exact_mod_cast hA2)
  have hsrc : ∀ ν, IsSourcePair ν ↔ ν = π ∨ ν = π' := fun ν ↦ by
    have : ν ∈ {π : AntipodalPairs X 5 | IsSourcePair π} ↔ ν ∈ ({π, π'} : Set _) := by
      rw [hππ']
    simpa using this
  have hπ : IsSourcePair π := (hsrc π).2 (Or.inl rfl)
  have hπ' : IsSourcePair π' := (hsrc π').2 (Or.inr rfl)
  have hadj : IsPrismAdjacent π π' :=
    isPrismAdjacent_of_natCard_le_nine hX hfull hc h5 h18 ht9.le (by omega) hπ hπ' hne
  -- Step 4: the ridge cap
  have hcap : ∀ R : Face X, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard ≤ 6 :=
    fun R hR ↦ ncard_extremePoints_ridge_le_six_of_forall_ne hX hfull hc h5 ν₀
      (fun H hH₀ K hK hKH ↦ by
        refine facet_ridge_le_six hX H.property ?_ hK hKH
        have hvH := hv0 (Quotient.mk _ H)
        rcases node_trichotomy hX hfull hc h5 h18.le hD (Quotient.mk _ H) with
          ⟨hu, -, -⟩ | ⟨hu, -, hv, he, -⟩ | ⟨-, -, hv, -⟩
        · -- a charged node other than `ν₀`: `ε = ℓ = 0`, so `(u, g) ∈ {(1, 0), (2, 1)}`
          obtain ⟨hε, -, hℓ⟩ := hrest _ (hmem' _ hu) hH₀
          obtain ⟨-, -, -, ha, -⟩ := hfacts _ hu
          obtain ⟨-, hug⟩ := ha (by omega)
          have hug := hug (by omega)
          simp only [pairCharge_eq_pairLift, pairLift_mk] at hε hug
          simp only [vertexSurplus] at hε
          rcases hug with ⟨h1, -⟩ | ⟨h2, hg⟩
          · left; omega
          · right; exact ⟨by omega, Or.inr (by omega)⟩
        · -- a source pair: `f₀ = 8` and `u = 0 ≠ 1 = e`
          simp only [pairCharge_eq_pairLift, pairLift_mk] at hu hv he
          simp only [vertexSurplus] at hv
          simp only [facetSurplus] at he
          right
          refine ⟨by omega, Or.inl ?_⟩
          rw [hu, facetSurplus]
          omega
        · -- no simplex node, as `σ_X = 0`
          exact absurd hv hvH) hR
  -- Step 6: a node `ν₉` outside `Nb(π) ∪ Nb(π')`
  have hnb : ∀ {ρ : AntipodalPairs X 5}, IsSourcePair ρ →
      {ν | IsPrismAdjacent ρ ν}.ncard = 4 := by
    rintro _ ⟨⟨F, hF⟩, rfl, hAF⟩
    rw [← Nat.card_coe_set_eq]
    exact (prismNeighbours_of_source hX hfull hc h5 h18 hF hAF).1
  obtain ⟨ν₉, hν₉⟩ : ∃ ν, ν ∉ {ν | IsPrismAdjacent π ν} ∪ {ν | IsPrismAdjacent π' ν} := by
    by_contra hall
    push Not at hall
    have h8 := Set.ncard_union_le {ν | IsPrismAdjacent π ν} {ν | IsPrismAdjacent π' ν}
    rw [eq_univ_of_forall hall, Set.ncard_univ, ht9, hnb hπ, hnb hπ'] at h8
    omega
  -- `ν₉` is neither source pair, hence charged
  have hν₉s : ¬ IsSourcePair ν₉ := fun h ↦ by
    rcases (hsrc ν₉).1 h with rfl | rfl
    · exact hν₉ (Or.inr hadj.symm)
    · exact hν₉ (Or.inl hadj)
  have hu₉ : 0 < pairCharge ν₉ := by
    rcases node_trichotomy hX hfull hc h5 h18.le hD ν₉ with
      ⟨hu, -, -⟩ | ⟨-, h, -⟩ | ⟨-, -, hv, -⟩
    · exact hu
    · exact absurd h hν₉s
    · exact absurd hv (hv0 ν₉)
  -- Step 5: a facet of `ν₉` has a ridge of type `Pr`
  have hneg : 2 * pairCharge ν₉ < pairLift vertexSurplus vertexSurplus_neg ν₉ +
      pairLift facetSurplus facetSurplus_neg ν₉ + pairLift toricG2 toricG2_neg ν₉ := by
    have hg0 := (hfacts ν₉ hu₉).2.1
    by_cases h₀ : ν₉ = ν₀
    · subst h₀
      omega
    · obtain ⟨hε, hd', -⟩ := hrest _ (hmem' _ hu₉) h₀
      omega
  induction ν₉ using Quotient.inductionOn with
  | h H =>
    simp only [pairCharge_eq_pairLift, pairLift_mk] at hneg
    obtain ⟨R, hR, hRH, hRP⟩ := exists_prism_ridge_of_facet hX H.property hcap hneg
    exact hν₉ (mem_prismNeighbours_of_natCard_eq_nine hX hfull hc h5 h18 ht9 hπ hπ' hadj hV6
      H.property hR hRH hRP)

end CentralAt

end KalaiD5
