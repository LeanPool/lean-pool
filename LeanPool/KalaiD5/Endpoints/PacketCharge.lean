/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.PacketRows
public import LeanPool.KalaiD5.Endpoints.ShoreLocalPrices
public import LeanPool.KalaiD5.LocalGeometry.PacketCharge

/-!
# Packets and stress share the charge

Packet charge, clause (c).

Notation: `mk = Quotient.mk _`, `A = simplexModel 3 ×ˢ simplexModel 1`,
`D = simplexModel 2 ×ˢ simplexModel 2`, `f₀ K = (extremePoints ℝ (K : Set E)).ncard`, and at a node
`ν`, `g = pairLift toricG2 toricG2_neg ν` and `u = pairCharge ν`, the values of `toricG2` and
`charge` at either facet of `ν`. `X` is a full-dimensional five-polytope centred at `0`, `𝒜` a
selection of source pairs, `V = polygonDefect X` and `S = chargeSum X`.
* `CentralAt.pairLift_toricG2_le_pairCharge`: if `f₀ X ≤ 18` and no facet has type `D`, every node
  has `g ≤ u`. A facet `H` has `f₀ H ≤ 9` (`CentralAt.two_mul_ncard_facet_le`), so
  `4 g ≤ 3 u + 4 δ` (`PolytopeSet.four_mul_toricG2_le_of_nine`), with `δ = 0` as `H` does
  not have type `D` (`PolytopeSet.vertexSurplus_eq_four_and_charge_eq_zero_iff`), and `u ≥ 0`
  (`PolytopeSet.charge_nonneg_of_finrank_eq_four`). This is the per-facet step of
  `CentralAt.four_mul_finsum_toricG2_le_three_mul`.
* `CentralAt.pairLift_toricG2_add_one_le_pairCharge_of_selectsK4`: if `f₀ X = 18` and the facet `F`
  of type `A` selects a `K₄`, every prism neighbour `ν = mk G` of `mk F` has `1 + g ≤ u`. The ridge
  `R = F ∩ G` has six vertices (`CentralAt.isPrismAdjacent_mk_iff`), so it contains a square `C`
  (`CombEquiv.typeA_ridges`), and `C` lies in a ridge `Y ≤ G` with five vertices
  (`CentralAt.exists_qpMate_of_selectsK4`); as `f₀ G ≤ 9`, clause (b)
  (`PolytopeSet.toricG2_add_one_le_charge_of_capped`, read inside the four-polytope `G`) applies.
* `CentralAt.packet_stress_budget`: if `f₀ X = 18`, no facet has type `D` and `V < 6`, then
  `4 |𝒜| + ∑ g ≤ S`. Each member of `𝒜` selects a `K₄`
  (`CentralAt.selectsK4_of_polygonDefect_lt_six`), its prism neighbours are four nodes
  (`CentralAt.prismNeighbours_of_source`), and those of different members are disjoint
  (`CentralAt.disjoint_star_of_polygonDefect_lt_six`). On their union `T`, of `4 |𝒜|`
  nodes, `u - g ≥ 1`; elsewhere `u - g ≥ 0`.

No ambient edge-count, facet-count or total-face budget is assumed. Clause (b) is
`KalaiD5.LocalGeometry.PacketCharge`; clause (a) is
`PolytopeSet.eq_of_prism_of_capped`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **Packet charge (c)**, first sentence: on a full-dimensional polytope `X` centred at `0`
in a five-dimensional space with at most `18` vertices and no facet of type `Δ₂ × Δ₂`, every
antipodal facet pair has `g ≤ u`. -/
theorem CentralAt.pairLift_toricG2_le_pairCharge [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard ≤ 18)
    (hD : ∀ G : Face X, G.rank = 5 → ¬ CombEquiv (G : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    (ν : AntipodalPairs X 5) : pairLift toricG2 toricG2_neg ν ≤ pairCharge ν := by
  induction ν using Quotient.inductionOn with
  | h G =>
    rw [pairCharge_eq_pairLift, pairLift_mk, pairLift_mk]
    obtain ⟨hG, h4⟩ := CentralAt.polytopeSet_facet hX G
    have h2 := CentralAt.two_mul_ncard_facet_le hX hfull hc h5 G
    have hv : vertexSurplus (G.1 : Set E) ≤ 4 := by unfold vertexSurplus; omega
    have hu := hG.charge_nonneg_of_finrank_eq_four h4
    have hg := hG.four_mul_toricG2_le_of_nine h4 hv
    have hnD : ¬ (vertexSurplus (G.1 : Set E) = 4 ∧ charge (G.1 : Set E) = 0) := fun h ↦
      hD G.1 G.2 ((hG.vertexSurplus_eq_four_and_charge_eq_zero_iff h4).1 h)
    simp only [hnD, ↓reduceIte] at hg
    omega

/-- **Packet charge (c)**, the targets: on a full-dimensional polytope `X` centred at `0` in
a five-dimensional space with `18` vertices, let `F` be a facet of type `Δ₃ × Δ₁` that selects a
`K₄`. Every prism neighbour `ν` of `{F, -F}` has `1 + g ≤ u`: a facet of `ν` has at most nine
vertices and a ridge with five vertices through a square, so clause (b) applies to it. -/
theorem CentralAt.pairLift_toricG2_add_one_le_pairCharge_of_selectsK4 [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    {ν : AntipodalPairs X 5}
    (hν : IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) ν) :
    pairLift toricG2 toricG2_neg ν + 1 ≤ pairCharge ν := by
  obtain ⟨R, G, hR, hRF, hR6, hRG, hGF, rfl⟩ :=
    (CentralAt.isPrismAdjacent_mk_iff hX hfull hc h5 hF _).1 hν
  rw [pairCharge_eq_pairLift, pairLift_mk, pairLift_mk]
  -- a square `C ≤ R`
  obtain ⟨R₀, rfl⟩ := Face.exists_ofFace_eq F R hRF
  have h3 := (CombEquiv.typeA_ridges (F.isFaceOf.polytopeSet hX) hA).2.2.2 R₀ hR hR6
  obtain ⟨⟨⟨C₀, hC₀R, hC₀, hC₀4⟩⟩, -⟩ := Nat.card_pos_iff.1 (by rw [h3]; norm_num)
  have hCR : F.ofFace C₀ ≤ F.ofFace R₀ := hC₀R
  -- the ridge `Y ≤ G` through `C` with five vertices
  obtain ⟨Y, hY, hCY, hYG, -, hY5⟩ := CentralAt.exists_qpMate_of_selectsK4 hX hfull hc h5 h18 hF
    hA hK4 hR hRF G.2 hRG hGF hC₀ hC₀4 hCR
  -- clause (b) in the four-polytope `G`, with at most nine vertices
  obtain ⟨hG, h4⟩ := CentralAt.polytopeSet_facet hX G
  have h2 := CentralAt.two_mul_ncard_facet_le hX hfull hc h5 G
  have hv : vertexSurplus (G.1 : Set E) ≤ 4 := by unfold vertexSurplus; omega
  let C' : Face (G.1 : Set E) :=
    ⟨F.ofFace C₀, (F.ofFace C₀).isFaceOf.of_subset G.1.isFaceOf (hCY.trans hYG)⟩
  let Y' : Face (G.1 : Set E) := ⟨Y, Y.isFaceOf.of_subset G.1.isFaceOf hYG⟩
  exact hG.toricG2_add_one_le_charge_of_capped h4 hv (Q := C') (Y := Y') hC₀4 hY hCY hY5

/-- **Packet charge (c)**, `4 A + G ≤ S`: on a
full-dimensional polytope `X` centred at `0` in a five-dimensional space with `18` vertices, no
facet of type `Δ₂ × Δ₂` and `V < 6`, a selection `𝒜` of source pairs has
`4 |𝒜| + ∑_π g(π) ≤ ∑_π u(π)`. The prism neighbours of the members of `𝒜` are `4 |𝒜|` distinct
nodes with `1 + g ≤ u`, and every other node has `g ≤ u`. -/
theorem CentralAt.packet_stress_budget [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18)
    (hD : ∀ G : Face X, G.rank = 5 → ¬ CombEquiv (G : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    (hV : polygonDefect X < 6) {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    4 * (𝒜.ncard : ℤ) + ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
      chargeSum X := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  -- the prism neighbours `Nb(π)`, `π ∈ 𝒜`: four nodes each, pairwise disjoint
  let t : AntipodalPairs X 5 → Finset (AntipodalPairs X 5) := fun π ↦
    Finset.univ.filter fun ν ↦ IsPrismAdjacent π ν
  have ht : ∀ π ∈ 𝒜.toFinset, (t π).card = 4 := fun π hπ ↦ by
    obtain ⟨F, rfl, hA⟩ := h𝒜 π (Set.mem_toFinset.1 hπ)
    rw [← (CentralAt.prismNeighbours_of_source hX hfull hc h5 h18 F.2 hA).1,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hd : ∀ π ∈ 𝒜.toFinset, ∀ π' ∈ 𝒜.toFinset, π ≠ π' → Disjoint (t π) (t π') :=
    fun π hπ π' hπ' hne ↦ by
      have h := CentralAt.disjoint_star_of_polygonDefect_lt_six hX hfull hc h5 h18 hV
        (h𝒜 π (Set.mem_toFinset.1 hπ)) (h𝒜 π' (Set.mem_toFinset.1 hπ')) hne
      rw [Finset.disjoint_left]
      intro ν h1 h2
      exact Set.disjoint_left.1 h (Set.mem_insert_of_mem _ (Finset.mem_filter.1 h1).2)
        (Set.mem_insert_of_mem _ (Finset.mem_filter.1 h2).2)
  set T := 𝒜.toFinset.biUnion t with hT
  have hTcard : T.card = 4 * 𝒜.ncard := by
    rw [Finset.card_biUnion hd, Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul,
      Set.ncard_eq_toFinset_card', mul_comm]
  -- `1 + g ≤ u` on `T`, `g ≤ u` elsewhere
  have hpt : ∀ ν, (if ν ∈ T then (1 : ℤ) else 0) + pairLift toricG2 toricG2_neg ν ≤
      pairCharge ν := by
    intro ν
    split_ifs with hν
    · obtain ⟨π, hπ, hνπ⟩ := Finset.mem_biUnion.1 hν
      obtain ⟨F, rfl, hA⟩ := h𝒜 π (Set.mem_toFinset.1 hπ)
      have := CentralAt.pairLift_toricG2_add_one_le_pairCharge_of_selectsK4 hX hfull hc h5 h18
        F.2 hA (CentralAt.selectsK4_of_polygonDefect_lt_six hX hfull hc h5 h18 F.2 hA hV)
        (Finset.mem_filter.1 hνπ).2
      omega
    · have := CentralAt.pairLift_toricG2_le_pairCharge hX hfull hc h5 h18.le hD ν
      omega
  have hsum := Finset.sum_le_sum fun ν (_ : ν ∈ Finset.univ) ↦ hpt ν
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    hTcard] at hsum
  rw [chargeSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  push_cast at hsum
  exact hsum

end KalaiD5
