/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceTargets2
public import LeanPool.KalaiD5.LocalGeometry.TypeESignature
public import LeanPool.KalaiD5.Counting.RidgeMoments

/-!
# Type-`E` nodes and the slot count `2D + 2n_E ≤ 4S - 2R`

Notation as in `KalaiD5.Endpoints.SourceTargets`: `mk = Quotient.mk _`,
`f₀ K = (extremePoints ℝ (K : Set E)).ncard`. `X` is a full-dimensional five-polytope centred at
`0` with `f₀ X = 18`, `𝒜` a selection of source pairs, `D = |selectedQP 𝒜|` and
`n_E = |typeENodes X|`. The moment `4S - 2R` is written `3 * chargeSum X - Z_X`, with `Z_X` the sum
of `flagDefect` over the facet pairs.

* `typeENodes X`: the facet pairs `{G, -G}` with `G` of type `E = pyr² (Δ₁ × Δ₁)`;
  `CentralAt.mk_mem_typeENodes_iff`: `{G, -G}` is such a node iff `v(G) = e(G) = 1`
  (type E signature (a)).
* (c) `CentralAt.two_mul_ncard_selectedQP_add_le`: `2D + 2n_E ≤ 3 * chargeSum X - Z_X`. For a node
  `ν = {G, -G}` let `μ(ν) = 3u(G) - z(G)` and `s(ν)` the number of selected edges with `ν` among
  their nodes (`CentralAt.nodesOf`). Then `μ(ν) = ∑_R (2f₁(R) - 3f₀(R))` over the ridges `R ⊆ G`
  (ridge moments), every term is `≥ 0` and is odd, hence `≥ 1`, when `f₀(R) = 5`; each such
  edge has a five-vertex lift in `G`, so `μ(ν) ≥ s(ν)`. At a type-`E` node `s(ν) = 0`, since
  target facets have at least seven vertices (`CentralAt.qpTargets_eligible`), and `μ(ν) ≥ 2`
  (type E signature (b)). Finally `∑_ν s(ν) = 2D`, since every edge has exactly two nodes
  (`CentralAt.ncard_nodesOf`).

All counts are read in `ℤ`; there is no natural-number subtraction.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Type-`E` nodes (source squares (f)) -/

/-- **Source squares (f)**: the *type-`E` nodes* of `X`, the antipodal facet pairs `{G, -G}`
with a facet of type `E = pyr² (Δ₁ × Δ₁)`. Their number is `n_E` of source ledger; by
`CentralAt.mk_mem_typeENodes_iff` they are the nodes with `v = e = 1`. -/
def typeENodes (X : Set E) : Set (AntipodalPairs X 5) :=
  {π | ∃ G : {G : Face X // G.rank = 5}, Quotient.mk _ G = π ∧
    CombEquiv (G.val : Set E) (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1))}

/-! ### Private helpers -/

/-- The elements at which a nonnegative integer function is at least `1` are at most its sum. -/
private theorem ncard_le_sum {α : Type*} [Fintype α] {f : α → ℤ} {p : α → Prop}
    (h1 : ∀ a, p a → 1 ≤ f a) (h0 : ∀ a, 0 ≤ f a) : ({a | p a}.ncard : ℤ) ≤ ∑ a, f a := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  push_cast
  exact Finset.sum_le_sum fun a _ ↦ by
    split_ifs with hp
    · exact h1 a hp
    · exact h0 a

/-- The cardinality of a set is the sum of its indicator, in `ℤ`. -/
private theorem ncard_eq_sum_ite {α : Type*} [Fintype α] (s : Set α) [DecidablePred (· ∈ s)] :
    (s.ncard : ℤ) = ∑ a, if a ∈ s then 1 else 0 := by
  rw [Finset.sum_boole, Set.filter_mem_univ_eq_toFinset, Set.ncard_eq_toFinset_card']

/-- **Double count of incidences**: if every element of `S` is incident with exactly two elements
of `α`, the incidences number `2 |S|`. -/
private theorem sum_ncard_incidence {α β : Type*} [Fintype α] [Finite β] (S : Set β)
    (r : β → Set α) (h : ∀ b ∈ S, (r b).ncard = 2) :
    ∑ a, {b | b ∈ S ∧ a ∈ r b}.ncard = 2 * S.ncard := by
  let := Fintype.ofFinite β
  classical
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.univ)
    (t := S.toFinset) (fun a b ↦ a ∈ r b)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at key
  calc ∑ a, {b | b ∈ S ∧ a ∈ r b}.ncard
      = ∑ a, (S.toFinset.filter fun b ↦ a ∈ r b).card := Finset.sum_congr rfl fun a _ ↦ by
        rw [Set.ncard_eq_toFinset_card']
        congr 1
        ext b
        simp
    _ = ∑ b ∈ S.toFinset, (Finset.univ.filter fun a ↦ a ∈ r b).card := key
    _ = ∑ b ∈ S.toFinset, 2 := Finset.sum_congr rfl fun b hb ↦ by
        rw [Set.filter_mem_univ_eq_toFinset, ← Set.ncard_eq_toFinset_card',
          h b (Set.mem_toFinset.1 hb)]
    _ = 2 * S.ncard := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']

namespace CentralAt

/-! ### Type-`E` nodes by their surpluses -/

/-- **Type E signature (a)** on nodes: the facet pair `{G, -G}` is a type-`E` node iff
`v(G) = e(G) = 1`. The other member of the pair is `-G`, which has the type of `G`; and `G` is a
polytope of dimension `4`, so `PolytopeSet.combEquiv_typeE_iff` applies. The hypotheses
`FullDim X`, `CentralAt 0 X` and `finrank ℝ E = 5` are not needed. -/
theorem mk_mem_typeENodes_iff (hX : PolytopeSet X) (G : {G : Face X // G.rank = 5}) :
    Quotient.mk _ G ∈ typeENodes X ↔
      vertexSurplus (G.val : Set E) = 1 ∧ facetSurplus (G.val : Set E) = 1 := by
  refine Iff.trans ?_
    ((G.val.isFaceOf.polytopeSet hX).combEquiv_typeE_iff
      (G.val.finrank_vectorSpan_of_rank_eq_add_one G.property))
  refine ⟨fun ⟨H, hH, hE⟩ ↦ ?_, fun hE ↦ ⟨G, rfl, hE⟩⟩
  change CombEquiv (G.val : Set E) _
  rcases Quotient.exact hH with h | h
  · rwa [h]
  · rw [h]
    exact combEquiv_neg hE

/-! ### (c): the slot count -/

/-- If the node `π` of a facet `G` is a node of the ridge pair `ρ`, some lift of `ρ` lies in
`G`. -/
private theorem exists_lift_le (hc : CentralAt 0 X) {ρ : AntipodalPairs X 4}
    {π : AntipodalPairs X 5} {G : {G : Face X // G.rank = 5}} (hG : Quotient.mk _ G = π)
    (h : π ∈ nodesOf ρ) :
    ∃ Z : {Z : Face X // Z.rank = 4}, Quotient.mk (antipodalSetoid X 4) Z = ρ ∧
      (Z.val : Set E) ⊆ G.val := by
  obtain ⟨Y, rfl, G', hG', hYG'⟩ := h
  change (Y.val : Set E) ⊆ G'.val at hYG'
  rcases Quotient.exact (hG'.trans hG.symm) with h | h
  · exact ⟨Y, rfl, h ▸ hYG'⟩
  · refine ⟨⟨⟨-(Y.val : Set E), hc.isFaceOf_neg Y.val.isFaceOf⟩,
      (Face.rank_eq_of_coe_eq_neg rfl).trans Y.property⟩, Quotient.sound (Or.inr (neg_neg _).symm),
          ?_⟩
    change -(Y.val : Set E) ⊆ G.val
    rw [h]
    exact neg_subset_neg.2 hYG'

/-- **Source ledger, Step 3**, at one facet `G`: the selected QP target edges with the node
of `G` among their nodes number at most `μ = 3u(G) - z(G)`. Each such edge has a lift `Y ⊆ G`
(`exists_lift_le`), a ridge of `G` with five vertices
(`CentralAt.ncard_extremePoints_of_mem_selectedQP`), and different edges have different lifts. By
ridge moments, `μ = ∑_R ε_R` over the ridges `R` of `G`, with `ε_R = 2f₁(R) - 3f₀(R) ≥ 0`;
at a five-vertex ridge `ε_R = 2f₁(R) - 15` is odd, so `ε_R ≥ 1`. -/
private theorem ncard_incident_le (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {𝒜 : Set (AntipodalPairs X 5)}
    (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) {π : AntipodalPairs X 5} (G : {G : Face X // G.rank = 5})
    (hG : Quotient.mk _ G = π) :
    ({ρ | ρ ∈ selectedQP 𝒜 ∧ π ∈ nodesOf ρ}.ncard : ℤ) ≤
      3 * charge (G.val : Set E) - flagDefect (G.val : Set E) := by
  have hGp := G.val.isFaceOf.polytopeSet hX
  have := hX.finite_face
  have := hGp.finite_face
  have : Finite (AntipodalPairs X 4) := Quotient.finite _
  have := Fintype.ofFinite {R : Face (G.val : Set E) // R.rank = 4}
  have hsum := hGp.finsum_ridgeMoment_ridges (G.val.finrank_vectorSpan_of_rank_eq_add_one
      G.property)
  rw [finsum_eq_sum_of_fintype] at hsum
  refine le_of_le_of_eq ?_ hsum
  -- the class of a ridge of `G`, as a ridge of `X`
  let f : {R : Face (G.val : Set E) // R.rank = 4} → AntipodalPairs X 4 :=
    fun R ↦ Quotient.mk _ ⟨G.val.ofFace R.val, (Face.rank_ofFace _ _).trans R.property⟩
  have hsub : {ρ | ρ ∈ selectedQP 𝒜 ∧ π ∈ nodesOf ρ} ⊆
      f '' {R | (extremePoints ℝ ((R.val : Face (G.val : Set E)) : Set E)).ncard = 5} := by
    rintro ρ ⟨hρ, hπ⟩
    obtain ⟨Z, hZ, hZG⟩ := exists_lift_le hc hG hπ
    refine ⟨⟨⟨Z.val, Z.val.isFaceOf.of_subset G.val.isFaceOf hZG⟩,
      (Face.rank_eq_of_coe_eq rfl).trans Z.property⟩,
      ncard_extremePoints_of_mem_selectedQP hX hfull hc h5 h18 h𝒜 hρ Z hZ, ?_⟩
    rw [← hZ]
    rfl
  have h1 : ({ρ | ρ ∈ selectedQP 𝒜 ∧ π ∈ nodesOf ρ}.ncard : ℤ) ≤
      ({R : {R : Face (G.val : Set E) // R.rank = 4} |
        (extremePoints ℝ ((R.val : Face (G.val : Set E)) : Set E)).ncard = 5}.ncard : ℤ) := by
    exact_mod_cast (ncard_le_ncard hsub (toFinite _)).trans (ncard_image_le (toFinite _))
  refine h1.trans (ncard_le_sum (fun R hR ↦ ?_) fun R ↦ ?_) <;>
  have hR3 : PolytopeSet ((R.val : Face (G.val : Set E)) : Set E) :=
      R.val.isFaceOf.polytopeSet hGp <;>
  have h3 := R.val.finrank_vectorSpan_of_rank_eq_add_one R.property <;>
  have e1 := hR3.ridgeMoment_eq_of_finrank_eq_three h3 <;>
  have e2 := hR3.ridgeMoment_nonneg_of_finrank_eq_three h3
  · rw [hR] at e1 e2 ⊢
    omega
  · exact e2

/-- **Source ledger, Step 3**, at one node `ν`: `s(ν) + 2 · [ν has type E] ≤ μ(ν)`, with
`s(ν)` the number of selected QP target edges with `ν` among their nodes and `μ(ν) = 3u - z` at a
facet of `ν` (`pairLift_mk`, `pairCharge_eq_pairLift`). At a type-`E` node, `f₀ = 6` while the
facets of a target node have at least seven vertices (`CentralAt.qpTargets_eligible`), so
`s(ν) = 0`, and `μ(ν) ≥ 2` (type E signature (b)); otherwise `ncard_incident_le`. -/
private theorem node_bound (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {𝒜 : Set (AntipodalPairs X 5)}
    (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) (π : AntipodalPairs X 5) [Decidable (π ∈ typeENodes X)] :
    ({ρ | ρ ∈ selectedQP 𝒜 ∧ π ∈ nodesOf ρ}.ncard : ℤ) +
        2 * (if π ∈ typeENodes X then 1 else 0) ≤
      3 * pairCharge π - pairLift flagDefect flagDefect_neg π := by
  obtain ⟨G, hG⟩ := Quotient.exists_rep (s := antipodalSetoid X 5) π
  have hμ : 3 * pairCharge π - pairLift flagDefect flagDefect_neg π =
      3 * charge (G.val : Set E) - flagDefect (G.val : Set E) := by
    rw [← hG]
    rfl
  rw [hμ]
  have hle := ncard_incident_le hX hfull hc h5 h18 h𝒜 G hG
  split_ifs with hE
  · obtain ⟨hv, he⟩ := (mk_mem_typeENodes_iff hX G).1 (hG ▸ hE)
    have h2 : 2 ≤ 3 * charge (G.val : Set E) - flagDefect (G.val : Set E) :=
      (G.val.isFaceOf.polytopeSet hX).two_le_three_mul_charge_sub_flagDefect
        (G.val.finrank_vectorSpan_of_rank_eq_add_one G.property) hv he
    have h0 : {ρ | ρ ∈ selectedQP 𝒜 ∧ π ∈ nodesOf ρ} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun ρ ⟨hρ, Y, hY, G', hG', hYG'⟩ ↦ ?_
      have hT : π ∈ qpTargets 𝒜 := ⟨G', hG', Y, hY ▸ hρ, hYG'⟩
      have h7 := ((qpTargets_eligible hX hfull hc h5 h18 h𝒜 hT).2 G hG).1
      simp only [vertexSurplus] at hv
      omega
    rw [h0, ncard_empty]
    push_cast
    linarith
  · linarith

/-- **Source ledger (c)**: `2D + 2n_E ≤ 4S - 2R`, with `D = |selectedQP 𝒜|`,
`n_E = |typeENodes X|` and the moment `4S - 2R` written as `3 * chargeSum X - Z_X`, where `Z_X` is
the sum of `flagDefect` over the facet pairs. Summing `s(ν) + 2 · [ν has type E] ≤ μ(ν)` over the
nodes `ν` (`node_bound`) and using `∑_ν s(ν) = 2D` (a double count of the pairs (node, edge):
every ridge pair has exactly two nodes, `CentralAt.ncard_nodesOf`). -/
theorem two_mul_ncard_selectedQP_add_le (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    2 * ((selectedQP 𝒜).ncard : ℤ) + 2 * ((typeENodes X).ncard : ℤ) ≤
      3 * chargeSum X - ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Finite (AntipodalPairs X 4) := Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 5)
  have := Fintype.ofFinite (AntipodalPairs X 4)
  have hD : 2 * ((selectedQP 𝒜).ncard : ℤ) =
      ∑ π, ({ρ | ρ ∈ selectedQP 𝒜 ∧ π ∈ nodesOf ρ}.ncard : ℤ) := by
    exact_mod_cast (sum_ncard_incidence (selectedQP 𝒜) nodesOf
      fun ρ _ ↦ ncard_nodesOf hX hfull hc h5 ρ).symm
  rw [chargeSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← Finset.sum_sub_distrib, hD, ncard_eq_sum_ite (typeENodes X), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun π _ ↦ node_bound hX hfull hc h5 h18 h𝒜 π

end CentralAt

end KalaiD5
