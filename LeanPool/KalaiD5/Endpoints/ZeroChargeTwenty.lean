/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.ProductCap
public import LeanPool.KalaiD5.Endpoints.TwentyPreamble
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces
public import LeanPool.KalaiD5.LocalGeometry.SmallPieces

/-!
# Zero total charge at `n = m = 20`, part (a)

Let `P` be a full-dimensional polytope centred at `0` in a five-dimensional space with `n = 20`
vertices and `m = 20` facets, `Q = polar P`, and suppose `r = chargeSum P = 0` and
`s = chargeSum (polar P) = 0`. Write `x = excess P`, `y = excess (polar P)` and
`k = incidenceSurplus P`.

* `excess_eq_twenty_of_chargeSum_eq_zero`: `x = y = 20`;
* `combEquiv_prism_of_chargeSum_eq_zero`: every facet of `P` and of `Q` has type
  `A = Δ₃ × Δ₁`.

Route. Charges of facets are nonnegative, so `r = s = 0` gives
`u = 0` at every facet; with `v ≤ 5` (`vertexSurplus_le_five_of_twenty`), each facet has type
`S`, `A` or `D` (`combEquiv_of_charge_eq_zero`) with `(e, g) = (0, 0)`, `(1, 0)`, `(1, 1)`
(`CombEquiv.signature_simplex`, `signature_typeA`, `signature_typeD`). On a shore `X` with ten
nodes, `Σ e ≤ 10`, and if some facet has type `D` then `Σ e ≤ 7`
(`CentralAt.natCard_nodes_le_seven_of_combEquiv_D`), since every node with `e = 1` has a facet
of type `A` or with `9` vertices (`shore_facts`). On `Q`, `2 Σ e = x` and
`G_Q = Σ g = 26 + k - 3 Σ e` (`finsum_pairLift_toricG2_polar`,
`finsum_pairLift_vertexSurplus_twenty_polar`); with `x ≥ 16`, `x ≡ 0 (mod 4)` (`excess_twenty`)
this forces `Σ e = 10`, `x = 20` (`excess_of_shore`): `Σ e = 8` would give `G_Q = 2 + k > 0`, a
`D` facet, and `Σ e ≤ 7`. The same on `P` gives `y = 20`. Then all ten nodes have `e = 1` and no
facet has type `D`, so every facet has type `A`. Theorem mixed simplex prism is not used.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-! ### One facet -/

/-- A facet (a face of rank `5`) of a polytope is a polytope of dimension `4`. -/
private theorem facet_aux {X : Set F} (hX : PolytopeSet X) (G : Face X) (hG : G.rank = 5) :
    PolytopeSet (G : Set F) ∧ finrank ℝ (vectorSpan ℝ (G : Set F)) = 4 := by
  refine ⟨G.isFaceOf.polytopeSet hX, ?_⟩
  have hne : (G : Set F).Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    have := (Face.rank_eq_zero_iff G).2 h0
    omega
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  omega

/-- A facet with `u = 0` and `v ≤ 5` has type `S`, `A` or `D` (small pieces (a)); its
`(e, g)` is `(0, 0)`, `(1, 0)` or `(1, 1)` accordingly, and a facet of type `D` has `9` vertices
(product type faces (d)). -/
private theorem facet_type {X : Set F} (hX : PolytopeSet X) (G : Face X) (hG : G.rank = 5)
    (hu : charge (G : Set F) = 0) (hv : vertexSurplus (G : Set F) ≤ 5) :
    facetSurplus (G : Set F) = 0 ∧ toricG2 (G : Set F) = 0 ∨
      CombEquiv (G : Set F) (simplexModel 3 ×ˢ simplexModel 1) ∧ facetSurplus (G : Set F) = 1 ∧
        toricG2 (G : Set F) = 0 ∨
      CombEquiv (G : Set F) (simplexModel 2 ×ˢ simplexModel 2) ∧
        (extremePoints ℝ (G : Set F)).ncard = 9 ∧ facetSurplus (G : Set F) = 1 ∧
        toricG2 (G : Set F) = 1 := by
  obtain ⟨hGp, h4⟩ := facet_aux hX G hG
  have h10 : (extremePoints ℝ (G : Set F)).ncard ≤ 10 := by
    simp only [vertexSurplus] at hv
    omega
  rcases hGp.combEquiv_of_charge_eq_zero h4 hu h10 with hS | hA | hD
  · obtain ⟨-, -, -, -, he, hg⟩ := hS.signature_simplex hGp h4
    exact Or.inl ⟨he, hg⟩
  · obtain ⟨-, -, -, -, he, hg⟩ := hA.signature_typeA hGp h4
    exact Or.inr (Or.inl ⟨hA, he, hg⟩)
  · obtain ⟨h9, -, -, -, he, hg⟩ := hD.signature_typeD hGp h4
    exact Or.inr (Or.inr ⟨hD, h9, he, hg⟩)

/-! ### One shore -/

namespace CentralAt

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- **The shore facts** for a full-dimensional polytope `X` centred at `0` in dimension five with
`20` vertices, `20` facets and charge sum `0`: with `Σ e` and `Σ g` the sums of `pairLift
facetSurplus` and `pairLift toricG2` over the ten nodes, `Σ e ≤ 10`; if `Σ g > 0` (a facet of
type `D`), then `Σ e ≤ 7` (the product lemma (d)); and if `Σ e = 10`, every facet has type `A`. -/
private theorem shore_facts {X : Set F} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ F = 5) (hn : fv X 1 = 20) (hm : fv X 5 = 20)
    (hr : chargeSum X = 0) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π ≤ 10 ∧
      (0 < ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π →
        ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π ≤ 7) ∧
      (∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π = 10 →
        ∀ G : Face X, G.rank = 5 → CombEquiv (G : Set F) (simplexModel 3 ×ˢ simplexModel 1)) := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hvs : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  -- ten nodes
  have hcard : (Fintype.card (AntipodalPairs X 5) : ℤ) = 10 := by
    have h := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hvs.ge
    rw [Nat.card_eq_fintype_card (α := AntipodalPairs X 5)] at h
    simp only [fv] at hm
    omega
  -- `u = 0` at every facet
  have hu : ∀ G : {G : Face X // G.rank = 5}, charge ((G : Face X) : Set F) = 0 := by
    intro G
    have hnn : ∀ π ∈ Finset.univ, 0 ≤ pairCharge (π : AntipodalPairs X 5) := fun π _ ↦
      Quotient.inductionOn π fun G ↦
        (facet_aux hX G.val G.property).1.charge_nonneg_of_finrank_eq_four
            (facet_aux hX G.val G.property).2
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (by rw [← finsum_eq_sum_of_fintype]; exact hr) (Quotient.mk _ G) (Finset.mem_univ _)
    exact h0
  have htype : ∀ G : {G : Face X // G.rank = 5}, _ := fun G ↦
    facet_type hX G.val G.property (hu G) (vertexSurplus_le_five_of_twenty hX hfull hc h5 hn hm
        G.val G.property)
  -- `e ≤ 1` at every node
  have he1 : ∀ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π ≤ 1 := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      rw [pairLift_mk]
      rcases htype G with ⟨he, -⟩ | ⟨-, he, -⟩ | ⟨-, -, he, -⟩ <;> omega
  have hsum1 : ∑ π : AntipodalPairs X 5, (1 : ℤ) = 10 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_one, hcard]
  -- a facet of type `D` caps `Σ e` at `7`
  have hD7 : ∀ G : {G : Face X // G.rank = 5},
      CombEquiv ((G : Face X) : Set F) (simplexModel 2 ×ˢ simplexModel 2) →
      ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π ≤ 7 := by
    intro G₀ hD
    have h7 := hc.natCard_nodes_le_seven_of_combEquiv_D hX hfull h5
      (by have := hX.fv_one_eq_ncard_extremePoints; omega) G₀.property hD
    set p : AntipodalPairs X 5 → Prop := fun π ↦ ∃ G : {G : Face X // G.rank = 5},
      Quotient.mk _ G = π ∧ (9 ≤ (extremePoints ℝ (G.val : Set F)).ncard ∨
        CombEquiv (G.val : Set F) (simplexModel 3 ×ˢ simplexModel 1)) with hp
    have hle : ∀ π ∈ Finset.univ, pairLift facetSurplus facetSurplus_neg π ≤
        if p π then (1 : ℤ) else 0 := by
      intro π _
      induction π using Quotient.inductionOn with
      | h G =>
        rw [pairLift_mk]
        rcases htype G with ⟨he, -⟩ | ⟨hA, he, -⟩ | ⟨-, h9, he, -⟩
        · split_ifs <;> omega
        · split_ifs with hpG
          · omega
          · exact absurd ⟨G, rfl, Or.inr hA⟩ hpG
        · split_ifs with hpG
          · omega
          · exact absurd ⟨G, rfl, Or.inl h9.ge⟩ hpG
    have hT : ∑ π : AntipodalPairs X 5, (if p π then (1 : ℤ) else 0) ≤ 7 := by
      rw [← Finset.natCast_card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact_mod_cast h7
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_le_sum hle).trans hT
  refine ⟨?_, ?_, ?_⟩
  · rw [finsum_eq_sum_of_fintype, ← hsum1]
    exact Finset.sum_le_sum fun π _ ↦ he1 π
  · intro hg
    rw [finsum_eq_sum_of_fintype] at hg
    obtain ⟨π, -, hπ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hg :
      ∑ _π : AntipodalPairs X 5, (0 : ℤ) < ∑ π, pairLift toricG2 toricG2_neg π)
    induction π using Quotient.inductionOn with
    | h G =>
      rw [pairLift_mk] at hπ
      rcases htype G with ⟨-, hg0⟩ | ⟨-, -, hg0⟩ | ⟨hD, -⟩
      · omega
      · omega
      · exact hD7 G hD
  · intro h10 G hG
    rcases htype ⟨G, hG⟩ with ⟨he, -⟩ | ⟨hA, -⟩ | ⟨hD, -⟩
    · exfalso
      have hlt : ∑ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π <
          ∑ π : AntipodalPairs X 5, (1 : ℤ) :=
        Finset.sum_lt_sum (fun π _ ↦ he1 π)
          ⟨Quotient.mk _ ⟨G, hG⟩, Finset.mem_univ _, by rw [pairLift_mk]; omega⟩
      rw [← finsum_eq_sum_of_fintype, h10, hsum1] at hlt
      omega
    · exact hA
    · have := hD7 ⟨G, hG⟩ hD
      omega

/-- The arithmetic of one shore: with `Σ e ≤ 10`, `Σ g > 0 → Σ e ≤ 7`, `2 Σ e = x`,
`Σ g = 26 + k - 3 Σ e`, `k ≥ 0`, `x ≥ 16` and `x ≡ 0 (mod 4)`, the shore has `Σ e = 10` and
`x = 20`. A shore with `Σ e = 8` has `Σ g = 2 + k > 0`, a facet of type `D`. -/
private theorem excess_of_shore {e g x k : ℤ} (he : e ≤ 10) (hD : 0 < g → e ≤ 7)
    (hx : 2 * e = x) (hg : g = 26 + k - 3 * e) (hk : 0 ≤ k) (h16 : 16 ≤ x) (h4 : x % 4 = 0) :
    e = 10 ∧ x = 20 := by
  by_cases hg0 : 0 < g
  · have := hD hg0
    omega
  · omega

end CentralAt

/-! ### Both shores -/

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- Both shores at `n = m = 20`, `r = s = 0`: the node sums of `e` are `10`, `x = y = 20`, and
the shore facts of `P` and of `Q = polar P`. -/
private theorem shores (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (hm : fv P 5 = 20) (hr : chargeSum P = 0)
    (hs : chargeSum (polar P) = 0) :
    (excess P = 20 ∧ excess (polar P) = 20) ∧
      (∀ F : Face P, F.rank = 5 → CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) ∧
      ∀ G : Face (polar P), G.rank = 5 →
        CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 3 ×ˢ simplexModel 1) := by
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have hpol : ∀ {j k : ℕ}, j + k = 6 → fv (polar P) k = fv P j := fun hjk ↦ by
    exact_mod_cast natCard_rank_polar hP h0 (by omega)
  have hnQ : fv (polar P) 1 = 20 := (hpol (j := 5) (by norm_num)).trans hm
  have hmQ : fv (polar P) 5 = 20 := (hpol (j := 1) (by norm_num)).trans hn
  have h2Q : fv (polar P) 2 = fv P 4 := hpol (by norm_num)
  obtain ⟨heP, hDP, hAP⟩ := shore_facts hP hfull hc h5 hn hm hr
  obtain ⟨heQ, hDQ, hAQ⟩ :=
    shore_facts hQ hP.fullDim_polar (centralAt_polar hc) h5' hnQ hmQ hs
  obtain ⟨hx16, hy16, hx4, hy4, -⟩ := excess_twenty hP hfull hc h5 hn hm
  obtain ⟨-, -, -, -, -, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  -- the shore `Q`: `2 Σ_{Q/±} e = x`, `G_Q = B_Q - 3 Σ_{Q/±} e + 2 r`
  have hxQ := two_mul_finsum_pairLift_facetSurplus_polar hP hfull hc h5
  have hgQ := finsum_pairLift_toricG2_polar hP hfull hc h5
  have hBQ := finsum_pairLift_vertexSurplus_twenty_polar hP hfull hc h5 hn hm
  -- the shore `P`: `2 Σ_{P/±} e = y`, `G_P = B_P - 3 Σ_{P/±} e + 2 s`
  have hyP := two_mul_finsum_pairLift_facetSurplus hP hfull hc h5
  have hgP := finsum_pairLift_toricG2 hP hfull hc h5
  have hBP := finsum_pairLift_vertexSurplus_twenty hP hfull hc h5 hn hm
  change _ = _ - _ + 2 * chargeSum P at hgQ
  change _ = _ - _ + 2 * chargeSum (polar P) at hgP
  rw [hr, hBQ] at hgQ
  rw [hs, hBP] at hgP
  have hx : 2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg π =
      excess P := by
    rw [hxQ, excess]
  have hy : 2 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π =
      excess (polar P) := by
    rw [hyP, excess, h2Q, hnQ, ← hm]
  obtain ⟨hQ10, hx20⟩ := excess_of_shore heQ hDQ hx (by rw [hgQ]; ring) hk hx16 hx4
  obtain ⟨hP10, hy20⟩ := excess_of_shore heP hDP hy (by rw [hgP]; ring) hk hy16 hy4
  exact ⟨⟨hx20, hy20⟩, hAP hP10, hAQ hQ10⟩

/-- **Zero charge twenty (a), the excesses**: let `P` be a full-dimensional polytope centred
at `0` in a five-dimensional space with `n = 20` vertices and `m = 20` facets. If the charge sums
`r = chargeSum P` and `s = chargeSum (polar P)` vanish, then `x = y = 20`. No bound on `s(P)` is
assumed. -/
theorem excess_eq_twenty_of_chargeSum_eq_zero (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (hm : fv P 5 = 20)
    (hr : chargeSum P = 0) (hs : chargeSum (polar P) = 0) :
    excess P = 20 ∧ excess (polar P) = 20 :=
  (shores hP hfull hc h5 hn hm hr hs).1

/-- **Zero charge twenty (a), the facet types**: let `P` be a full-dimensional polytope
centred at `0` in a five-dimensional space with `n = 20` vertices and `m = 20` facets. If the
charge sums `r = chargeSum P` and `s = chargeSum (polar P)` vanish, then every facet of `P` and
every facet of `Q = polar P` is combinatorially equivalent to `A = Δ₃ × Δ₁`. No bound on `s(P)`
is assumed, and mixed simplex prism is not used. -/
theorem combEquiv_prism_of_chargeSum_eq_zero (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (hm : fv P 5 = 20)
    (hr : chargeSum P = 0) (hs : chargeSum (polar P) = 0) :
    (∀ F : Face P, F.rank = 5 → CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) ∧
      ∀ G : Face (polar P), G.rank = 5 →
        CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 3 ×ˢ simplexModel 1) :=
  (shores hP hfull hc h5 hn hm hr hs).2

end CentralAt

end KalaiD5
