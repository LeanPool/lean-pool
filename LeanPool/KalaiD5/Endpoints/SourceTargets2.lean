/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceTargets

/-!
# Selected QP target edges and their target nodes: `D ≤ C(K, 2)`

Notation as in `KalaiD5.Endpoints.SourceTargets`: `mk = Quotient.mk _` and
`f₀ K = (extremePoints ℝ (K : Set E)).ncard`.

* `CentralAt.ncard_selectedQP_le_choose`: the target nodes of a selected QP target edge `{Y, -Y}`
  are the nodes of the two facets `G ≠ H` through `Y` (cnt in diamond), and `H ≠ -G`; so they
  form a `2`-element set of target nodes. Two different selected edges, whose lifts have five
  vertices (`CentralAt.ncard_extremePoints_of_mem_selectedQP`), have different target-node sets
  (source triangles (e), through `CentralAt.ncard_inter_add_ncard_inter_neg_le_nine`), so
  `D ≤ C(K, 2)` by `Finset.card_powersetCard`.

All counts are natural-number cardinalities; there is no subtraction.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

/-- A facet of a full-dimensional five-polytope is nonempty and proper. -/
private theorem facet_nonempty_ne (hfull : FullDim X) (h5 : finrank ℝ E = 5) {G : Face X}
    (hG : G.rank = 5) : (G : Set E).Nonempty ∧ (G : Set E) ≠ X := by
  have hne : (G : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hG]
    omega
  refine ⟨hne, fun h ↦ ?_⟩
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  rw [hG, h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top] at this
  omega

/-- The vertices of a face of `X` below a face `L` are vertices of `L`. -/
private theorem extremePoints_subset_of_le {K L : Face X} (h : K ≤ L) :
    extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (L : Set E) := fun x hx ↦ by
  have hx := (Set.ext_iff.1 K.isFaceOf.extremePoints_eq x).1 hx
  exact (Set.ext_iff.1 L.isFaceOf.extremePoints_eq x).2 ⟨h hx.1, hx.2⟩

/-- Two members of one antipodal pair are equal or antipodal. -/
private theorem coe_eq_or_eq_neg {k : ℕ} {G H : {G : Face X // G.rank = k}}
    (h : Quotient.mk (antipodalSetoid X k) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-- If lifts `Y'` of `{Y, -Y}` and `G'` of `{G, -G}` satisfy `Y' ⊆ G'`, then `Y ⊆ G` or
`-Y ⊆ G`. -/
private theorem subset_or_neg_subset {k l : ℕ} {Y Y' : {Y : Face X // Y.rank = k}}
    {G G' : {G : Face X // G.rank = l}}
    (hY : Quotient.mk (antipodalSetoid X k) Y' = Quotient.mk _ Y)
    (hG : Quotient.mk (antipodalSetoid X l) G' = Quotient.mk _ G) (h : Y'.val ≤ G'.val) :
    (Y.val : Set E) ⊆ G.val ∨ -(Y.val : Set E) ⊆ G.val := by
  change (Y'.val : Set E) ⊆ G'.val at h
  rcases coe_eq_or_eq_neg hY with hY | hY <;> rcases coe_eq_or_eq_neg hG with hG | hG <;>
    rw [hY, hG] at h
  · exact Or.inl h
  · exact Or.inr (by simpa using neg_subset_neg.2 h)
  · exact Or.inr h
  · exact Or.inl (neg_subset_neg.1 h)

namespace CentralAt

/-- The antipode `-G` of a face of rank `k` of a set centred at `0`. -/
private def negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    {G : Face X // G.rank = k} :=
  ⟨⟨-(G.val : Set E), hc.isFaceOf_neg G.val.isFaceOf⟩,
      (Face.rank_eq_of_coe_eq_neg rfl).trans G.property⟩

@[simp]
private theorem coe_negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    ((negRk hc G).val : Set E) = -(G.val : Set E) :=
  rfl

private theorem mk_negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    Quotient.mk (antipodalSetoid X k) (negRk hc G) = Quotient.mk _ G :=
  Quotient.sound (Or.inr (neg_neg _).symm)

/-- A nonempty subset of a facet `G` is not contained in `-G`, since `G ∩ -G = ∅`. -/
private theorem not_subset_neg (hc : CentralAt 0 X) (hfull : FullDim X) (h5 : finrank ℝ E = 5)
    {G : Face X} (hG : G.rank = 5) {Z : Set E} (hZ : Z.Nonempty) (hZG : Z ⊆ G) :
    ¬ Z ⊆ -(G : Set E) := fun h ↦ by
  obtain ⟨x, hx⟩ := hZ
  have := hc.inter_neg_eq_empty G.isFaceOf (facet_nonempty_ne hfull h5 hG).2
  exact (eq_empty_iff_forall_notMem.1 this) x ⟨hZG hx, h hx⟩

/-! ### The nodes of a ridge pair -/

/-- The facet pairs containing the ridge pair `ρ`: the nodes `{G, -G}` with `G` containing a
lift of `ρ`. -/
def nodesOf (ρ : AntipodalPairs X 4) : Set (AntipodalPairs X 5) :=
  {π | ∃ Y : {Y : Face X // Y.rank = 4}, Quotient.mk _ Y = ρ ∧
    ∃ G : {G : Face X // G.rank = 5}, Quotient.mk _ G = π ∧ Y.val ≤ G.val}

/-- Cnt in diamond, ridge neighbours (a): a ridge `Y` lies in exactly two facets
`G ≠ H`, and `H ≠ -G`. -/
private theorem exists_two_facets (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (Y : {Y : Face X // Y.rank = 4}) :
    ∃ G H : {G : Face X // G.rank = 5}, Y.val ≤ G.val ∧ Y.val ≤ H.val ∧ H.val ≠ G.val ∧
      (H.val : Set E) ≠ -(G.val : Set E) ∧ ∀ K : Face X, K.rank = 5 → Y.val ≤ K → K = G.val ∨ K =
          H.val := by
  have hdim : finrank ℝ (vectorSpan ℝ X) = 3 + 2 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  obtain ⟨G, -, -, -⟩ := Nat.card_eq_two_iff.1 (hX.natCard_facets_ge_ridge hdim Y.val Y.property)
  have hG : G.val.rank = 5 := G.property.2
  have hY := Y.property
  obtain ⟨H, ⟨hH, hYH, hHG⟩, huniq⟩ := existsUnique_ridge_neighbour hX hfull (by omega)
    (F := G.val) (R := Y.val) (by omega) (by omega) G.property.1
  refine ⟨⟨G.val, hG⟩, ⟨H, by omega⟩, G.property.1, hYH, hHG,
    ridge_neighbour_ne_neg hc hfull (by omega) (hG.trans h5.symm) (by omega) G.property.1 hYH,
    fun K hK hYK ↦ ?_⟩
  by_cases hKG : K = G.val
  · exact Or.inl hKG
  · exact Or.inr (huniq K ⟨by omega, hYK, hKG⟩)

/-- The nodes of a ridge pair `{Y, -Y}` are the nodes of the two facets through `Y`. -/
private theorem nodesOf_mk (hc : CentralAt 0 X) {Y : {Y : Face X // Y.rank = 4}}
    {G H : {G : Face X // G.rank = 5}} (hYG : Y.val ≤ G.val) (hYH : Y.val ≤ H.val)
    (hall : ∀ K : Face X, K.rank = 5 → Y.val ≤ K → K = G.val ∨ K = H.val) :
    nodesOf (Quotient.mk _ Y) =
      {(Quotient.mk _ G : AntipodalPairs X 5), (Quotient.mk _ H : AntipodalPairs X 5)} := by
  ext π
  constructor
  · rintro ⟨Y', hY', K, rfl, hY'K⟩
    have key : ∀ K' : {G : Face X // G.rank = 5},
        Quotient.mk (antipodalSetoid X 5) K' = Quotient.mk _ K → Y.val ≤ K'.val →
          (Quotient.mk _ K : AntipodalPairs X 5) ∈
            ({(Quotient.mk _ G : AntipodalPairs X 5), (Quotient.mk _ H : AntipodalPairs X 5)} :
              Set (AntipodalPairs X 5)) := by
      intro K' hK' hYK'
      rcases hall K'.val K'.property hYK' with h | h
      · exact Or.inl (hK'.symm.trans (congrArg _ (Subtype.ext h)))
      · exact Or.inr (hK'.symm.trans (congrArg _ (Subtype.ext h)))
    rcases subset_or_neg_subset hY' rfl hY'K with h | h
    · exact key K rfl h
    · refine key (negRk hc K) (mk_negRk hc K) ?_
      change (Y.val : Set E) ⊆ -(K.val : Set E)
      simpa using neg_subset_neg.2 h
  · rintro (rfl | rfl)
    · exact ⟨Y, rfl, G, rfl, hYG⟩
    · exact ⟨Y, rfl, H, rfl, hYH⟩

/-- A ridge pair has exactly two nodes (cnt in diamond: a ridge `Y` lies in exactly two
facets `G ≠ H`, and `H ≠ -G`). -/
theorem ncard_nodesOf (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (ρ : AntipodalPairs X 4) : (nodesOf ρ).ncard = 2 := by
  obtain ⟨Y, rfl⟩ := Quotient.exists_rep (s := antipodalSetoid X 4) ρ
  obtain ⟨G, H, hYG, hYH, hHG, hHnG, hall⟩ := exists_two_facets hX hfull hc h5 Y
  rw [nodesOf_mk hc hYG hYH hall]
  refine ncard_pair fun h ↦ ?_
  rcases coe_eq_or_eq_neg h with h' | h'
  · exact hHG (SetLike.coe_injective h').symm
  · exact hHnG (by rw [h', neg_neg])

/-! ### Source triangles (e) and source ledger (b) -/

/-- **Source triangles (e)**, in the form used: let `Y, Z` be ridges with five vertices,
`G ≠ H` facets through `Y`, and `Z ⊆ G`, `Z ⊆ K` for a facet `K ∈ {H, -H}`. Then `Z = Y`: if
`K = H`, then `Z ⊆ G ∩ H = Y`; if `K = -H`, then `f₀ (G ∩ H) + f₀ (G ∩ -H) ≥ 5 + 5`, against
`CentralAt.ncard_inter_add_ncard_inter_neg_le_nine`. -/
private theorem eq_of_le_inter (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {Y Z G H K : Face X}
    (hY : Y.rank = 4) (hZ : Z.rank = 4) (hY5 : (extremePoints ℝ (Y : Set E)).ncard = 5)
    (hZ5 : (extremePoints ℝ (Z : Set E)).ncard = 5) (hG : G.rank = 5) (hH : H.rank = 5)
    (hYG : Y ≤ G) (hYH : Y ≤ H) (hGH : G ≠ H) (hZG : Z ≤ G) (hZK : Z ≤ K)
    (hKH : (K : Set E) = H ∨ (K : Set E) = -(H : Set E)) : Z = Y := by
  have hGHY : (G : Set E) ∩ H = Y :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hYG hYH (by omega) (by omega) hGH
  rcases hKH with hK | hK
  · have hZY : Z ≤ Y := fun x hx ↦ by
      rw [← SetLike.mem_coe, ← hGHY]
      exact ⟨hZG hx, hK ▸ hZK hx⟩
    exact hZY.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega
  · exfalso
    have h9 := ncard_inter_add_ncard_inter_neg_le_nine hX hc h18 (facet_nonempty_ne hfull h5 hG).2
      (facet_nonempty_ne hfull h5 hH).2
    rw [hGHY, hY5] at h9
    let W : Face X := ⟨(G : Set E) ∩ -(H : Set E), G.isFaceOf.inter (hc.isFaceOf_neg H.isFaceOf)⟩
    have hZW : Z ≤ W := fun x hx ↦ ⟨hZG hx, hK ▸ hZK hx⟩
    have := ncard_le_ncard (extremePoints_subset_of_le hZW)
      (W.isFaceOf.polytopeSet hX).extremePoints_finite
    change _ ≤ (extremePoints ℝ ((G : Set E) ∩ -(H : Set E))).ncard at this
    omega

/-- **Source triangles (e)**, Step 2 of source ledger: a selected QP target edge is
determined by its target nodes. Let `G ≠ H` be the facets through a lift `Y₁` of `ρ₁`. Some lift
`Z` of `ρ₂` lies in `G`; the other facet `K` through `Z` has a node of `ρ₁`, so `K ∈ {H, -H}`
(`K = -G` is impossible since `Z ⊆ G`), and `Z = Y₁` by `eq_of_le_inter`. -/
private theorem eq_of_nodesOf_eq (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {𝒜 : Set (AntipodalPairs X 5)}
    (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) {ρ₁ ρ₂ : AntipodalPairs X 4} (hρ₁ : ρ₁ ∈ selectedQP 𝒜)
    (hρ₂ : ρ₂ ∈ selectedQP 𝒜) (hN : nodesOf ρ₁ = nodesOf ρ₂) : ρ₁ = ρ₂ := by
  obtain ⟨Y₁, rfl⟩ := Quotient.exists_rep (s := antipodalSetoid X 4) ρ₁
  obtain ⟨Y₂, rfl⟩ := Quotient.exists_rep (s := antipodalSetoid X 4) ρ₂
  have hY₁5 := ncard_extremePoints_of_mem_selectedQP hX hfull hc h5 h18 h𝒜 hρ₁ Y₁ rfl
  obtain ⟨G, H, hY₁G, hY₁H, hHG, -, hall⟩ := exists_two_facets hX hfull hc h5 Y₁
  -- a lift `Z` of `ρ₂` contained in `G`
  obtain ⟨Z, hZ, hZG⟩ : ∃ Z : {Z : Face X // Z.rank = 4},
      Quotient.mk (antipodalSetoid X 4) Z = Quotient.mk _ Y₂ ∧ Z.val ≤ G.val := by
    have hG : Quotient.mk _ G ∈ nodesOf (Quotient.mk _ Y₁) := ⟨Y₁, rfl, G, rfl, hY₁G⟩
    rw [hN] at hG
    obtain ⟨Y', hY', G', hG', hY'G'⟩ := hG
    rcases subset_or_neg_subset hY' hG' hY'G' with h | h
    · exact ⟨Y₂, rfl, h⟩
    · exact ⟨negRk hc Y₂, mk_negRk hc Y₂, h⟩
  have hZ5 := ncard_extremePoints_of_mem_selectedQP hX hfull hc h5 h18 h𝒜 hρ₂ Z hZ
  -- the other facet `K` through `Z`
  have hG5 := G.property
  have hZ4 := Z.property
  obtain ⟨K, ⟨hK, hZK, hKG⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega) (F := G.val)
    (R := Z.val) (by omega) (by omega) hZG
  have hK5 : K.rank = 5 := by omega
  have hKN : Quotient.mk _ (⟨K, hK5⟩ : {G : Face X // G.rank = 5}) ∈
      nodesOf (Quotient.mk _ Y₁) := by
    rw [hN, ← hZ]
    exact ⟨Z, rfl, ⟨K, hK5⟩, rfl, hZK⟩
  obtain ⟨Y', hY', K', hK', hY'K'⟩ := hKN
  have hZY : Z.val = Y₁.val := by
    refine eq_of_le_inter hX hfull hc h5 h18 Y₁.property Z.property hY₁5 hZ5 G.property H.property
        hY₁G hY₁H hHG.symm hZG
      hZK ?_
    rcases subset_or_neg_subset hY' hK' hY'K' with h | h
    · rcases hall K hK5 h with h' | h'
      · exact absurd h' hKG
      · exact Or.inl (by rw [h'])
    · have h'' : Y₁.val ≤ (negRk hc ⟨K, hK5⟩).val := by
        change (Y₁.val : Set E) ⊆ -(K : Set E)
        simpa using neg_subset_neg.2 h
      rcases hall _ (negRk hc ⟨K, hK5⟩).property h'' with h' | h'
      · refine absurd ?_ (not_subset_neg hc hfull h5 hK5 (Z := (Z.val : Set E)) ?_ hZK)
        · change (Z.val : Set E) ⊆ ((negRk hc ⟨K, hK5⟩).val : Set E)
          rw [h']
          exact hZG
        · exact ne_empty_iff_nonempty.1 fun h ↦ by
            have := (Face.rank_eq_zero_iff Z.val).2 h
            omega
      · exact Or.inr (by rw [← h', coe_negRk, neg_neg])
  rw [← hZ, show Y₁ = Z from Subtype.ext hZY.symm]

/-- **Source ledger (b)**: `D ≤ C(K, 2)`. The target nodes of a selected QP target edge
form a `2`-element subset of the `K` target nodes (cnt in diamond: a ridge lies in two
facets, which are not antipodal), and the edge is determined by it (source triangles (e)). -/
theorem ncard_selectedQP_le_choose (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {𝒜 : Set (AntipodalPairs X 5)}
    (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    (selectedQP 𝒜).ncard ≤ (qpTargets 𝒜).ncard.choose 2 := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  rw [ncard_eq_toFinset_card _ (qpTargets 𝒜).toFinite, ← Finset.card_powersetCard,
    ← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn (fun ρ ↦ (nodesOf ρ).toFinite.toFinset) (fun ρ hρ ↦ ?_)
    (fun ρ₁ hρ₁ ρ₂ hρ₂ h ↦ eq_of_nodesOf_eq hX hfull hc h5 h18 h𝒜 hρ₁ hρ₂
      (Finite.toFinset_inj.1 h))
  rw [Finset.mem_coe, Finset.mem_powersetCard, Finite.toFinset_subset_toFinset,
    ← ncard_eq_toFinset_card _ (toFinite _)]
  refine ⟨?_, ncard_nodesOf hX hfull hc h5 ρ⟩
  rintro π ⟨Y, rfl, G, rfl, hYG⟩
  exact ⟨G, rfl, Y, hρ, hYG⟩

end CentralAt

end KalaiD5
