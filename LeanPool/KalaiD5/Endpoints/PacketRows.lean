/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.FourTargetStarCount
public import LeanPool.KalaiD5.Endpoints.SourceEnvelope
public import LeanPool.KalaiD5.Endpoints.SourceSignCounts2
public import LeanPool.KalaiD5.Endpoints.SourceTargets

/-!
# Disjoint source stars, four eligible targets and residual neighbours

Parts (a)-(d) of the packet rows, with the QP-mate clause of the source packets. An eligible target
carries both a prism and a QP.

Notation: `mk = Quotient.mk _`, `A = simplexModel 3 ×ˢ simplexModel 1`,
`f₀ K = (extremePoints ℝ (K : Set E)).ncard`, `V = polygonDefect X` and
`t = Nat.card (AntipodalPairs X 5)`. `X` is a full-dimensional five-polytope centred at `0` with
`f₀ X = 18`, and `𝒜` is a selection of source pairs. The star `S(π)` of a node is `π` together
with its prism neighbours `Nb(π)` (`CentralAt.star`, `KalaiD5.Endpoints.FourTargetStarCount`).

* Source packets (b), `CentralAt.exists_qpMate_of_selectsK4`: if the facet `F` of type `A`
  selects a `K₄`, `R ≤ F` is a ridge and `G ≠ F` the other facet through `R`, then each square
  `C ≤ R` lies in a ridge `Y ≤ G`, `Y ≠ R`, with five vertices: `Y` is the ridge other than `R`
  between `C` and `G` (`Face.ncard_Ioo_eq_two`), it is not contained in `F`, as `F ∩ G = R`, and
  `CentralAt.ncard_extremePoints_qpRidge` applies.
* (a) `CentralAt.mem_qpTargets_of_selectsK4`: if `mk F ∈ 𝒜` and `F` selects a `K₄`, every prism
  neighbour `mk G` of `mk F` is a target node: a square `C` of the six-vertex ridge `R = F ∩ G`
  (`CombEquiv.typeA_ridges`) has `q_C = 3`, and the ridge `Y` above is a selected QP ridge in `G`.
  The rest of (a) is not restated: `F` selects a `K₄` at `V < 6`
  (`CentralAt.selectsK4_of_polygonDefect_lt_six`), its four target nodes are distinct and not
  source pairs (`CentralAt.prismNeighbours_of_source`, `CentralAt.not_isPrismAdjacent_of_selectsK4`)
  and eligible (`CentralAt.qpTargets_eligible`).
* (b) `CentralAt.disjoint_star_of_polygonDefect_lt_six`: at `V < 6` the stars of two different
  source pairs are disjoint (`CentralAt.selectsK4_of_polygonDefect_lt_six`,
  `CentralAt.disjoint_star_of_selectsK4`). Hence
  `CentralAt.four_mul_ncard_le_ncard_qpTargets_of_polygonDefect_lt_six` (`4A ≤ K`, the four-element
  sets `Nb(π)`, `π ∈ 𝒜`, are disjoint subsets of `qpTargets 𝒜`) and
  `CentralAt.five_mul_ncard_le_natCard_of_polygonDefect_lt_six` (`5A ≤ t`), by counting a union of
  pairwise disjoint sets of equal size.
* (c) `CentralAt.natCard_sourcePairs_le_one`: `t ≤ 9` and `V < 6` give `A_X ≤ 1`. The second
  sentence is `CentralAt.natCard_sourcePairs_le_two`.
* (d) `CentralAt.isPrismAdjacent_of_natCard_le_nine`: at `t ≤ 9` and `V < 12` two different source
  pairs are prism-adjacent (`CentralAt.twelve_le_polygonDefect_of_ne_of_not_isPrismAdjacent`).
  `CentralAt.residualNeighbours π π'` is `Nb(π) \ {π'}`;
  `CentralAt.ncard_union_residualNeighbours_eq_six`: for prism-adjacent source pairs the residual
  neighbours are six distinct nodes (`CentralAt.prismNeighbours_of_source`,
  `CentralAt.not_isPrismAdjacent_of_common`), and
  `CentralAt.not_isSourcePair_of_mem_residualNeighbours`: at `t ≤ 10` and `V < 12` none of them is a
  source pair.

`K` of C is the number of eligible target nodes `(qpTargets 𝒜).ncard`, not the number `D` of
selected QP target edges.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

/-- If `s` is finite and the sets `f a`, `a ∈ s`, are pairwise disjoint with `n` elements each,
their union has `n * s.ncard` elements. -/
private theorem ncard_biUnion_eq_mul {α β : Type*} [Finite β] {s : Set α} (hs : s.Finite)
    {f : α → Set β} {n : ℕ} (hf : ∀ a ∈ s, (f a).ncard = n) (hd : s.PairwiseDisjoint f) :
    (⋃ a ∈ s, f a).ncard = n * s.ncard := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    have hdisj : Disjoint (f a) (⋃ b ∈ s, f b) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun b hb ↦ hd (mem_insert _ _) (mem_insert_of_mem _ hb) fun h ↦ ha (h ▸ hb)
    rw [biUnion_insert, ncard_union_eq hdisj (toFinite _) (toFinite _),
      ih (fun b hb ↦ hf b (mem_insert_of_mem _ hb)) (hd.subset (subset_insert _ _)),
      hf a (mem_insert _ _), ncard_insert_of_notMem ha hs]
    ring

/-- The set of prism neighbours of a source pair has four elements
(`CentralAt.prismNeighbours_of_source`). -/
private theorem ncard_prismNeighbours [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {π : AntipodalPairs X 5} (hπ : IsSourcePair π) : {ν | IsPrismAdjacent π ν}.ncard = 4 := by
  obtain ⟨F, rfl, hA⟩ := hπ
  rw [← Nat.card_coe_set_eq]
  exact (CentralAt.prismNeighbours_of_source hX hfull hc h5 h18 F.2 hA).1

/-- Let `R ≤ F` and `R ≤ G` be a ridge in two distinct facets and `C ≤ R` a face of rank `3`. The
ridge `Y` other than `R` between `C` and `G` is not contained in `F`, as `F ∩ G = R`. -/
private theorem exists_ridge_ne_of_le (hX : PolytopeSet X) {F G R C : Face X} (hF : F.rank = 5)
    (hG : G.rank = 5) (hR : R.rank = 4) (hRF : R ≤ F) (hRG : R ≤ G) (hGF : G ≠ F)
    (hC : C.rank = 3) (hCR : C ≤ R) :
    ∃ Y : Face X, Y.rank = 4 ∧ C ≤ Y ∧ Y ≤ G ∧ Y ≠ R ∧ ¬ Y ≤ F := by
  have hFG : (F : Set E) ∩ G = R :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hRF hRG (by omega) (by omega) hGF.symm
  obtain ⟨hcard, hmid⟩ := Face.ncard_Ioo_eq_two hX (hCR.trans hRG) (by omega : G.rank = C.rank + 2)
  obtain ⟨Y, hY, hYR⟩ : ∃ Y ∈ Ioo C G, Y ≠ R := by
    by_contra! h
    have hsub : Ioo C G ⊆ {R} := fun Y hY ↦ h Y hY
    have := ncard_le_ncard hsub (finite_singleton R)
    rw [ncard_singleton] at this
    omega
  have hYr : Y.rank = 4 := by have := hmid Y hY; omega
  refine ⟨Y, hYr, hY.1.le, hY.2.le, hYR, fun hYF ↦ ?_⟩
  have hYR' : Y ≤ R := fun x hx ↦ by
    change x ∈ (R : Set E)
    rw [← hFG]
    exact ⟨hYF hx, hY.2.le hx⟩
  exact hYR (hYR'.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega)

/-! ### Residual neighbours -/

/-- The *residual neighbours* of `π` with respect to `π'` (packet rows (d)): the prism
neighbours of `π` other than `π'`. -/
def CentralAt.residualNeighbours (π π' : AntipodalPairs X 5) : Set (AntipodalPairs X 5) :=
  {ν | IsPrismAdjacent π ν ∧ ν ≠ π'}

/-! ### Source packets (b) -/

/-- **Source packets (b)**: let `F` be a facet of type `A` that selects a `K₄`, `R ≤ F` a
ridge and `G ≠ F` a facet through `R`. Then each square `C ≤ R` lies in a ridge `Y ≤ G` other than
`R` with five vertices. So `R` with these ridges is a full prism packet in `G`. -/
theorem CentralAt.exists_qpMate_of_selectsK4 [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    {R G : Face X} (hR : R.rank = 4) (hRF : R ≤ F) (hG : G.rank = 5) (hRG : R ≤ G)
    (hGF : G ≠ F) {C : Face X} (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCR : C ≤ R) :
    ∃ Y : Face X, Y.rank = 4 ∧ C ≤ Y ∧ Y ≤ G ∧ Y ≠ R ∧
      (extremePoints ℝ (Y : Set E)).ncard = 5 := by
  obtain ⟨Y, hY, hCY, hYG, hYR, hYF⟩ := exists_ridge_ne_of_le hX hF hG hR hRF hRG hGF hC hCR
  have hCF : C ≤ F := hCR.trans hRF
  exact ⟨Y, hY, hCY, hYG, hYR, CentralAt.ncard_extremePoints_qpRidge hX hfull hc h5 h18 hF hA hC
    hC4 hCF (hK4 C hC hC4 hCF) hY hCY hYF⟩

/-! ### Packet rows (a): four eligible targets -/

/-- **Packet rows (a)**: let `F` be a facet of type `A` that selects a `K₄`, with `mk F` in
the selection `𝒜`. Then every prism neighbour of `mk F` is a target node of `𝒜`: it contains a
selected QP ridge. -/
theorem CentralAt.mem_qpTargets_of_selectsK4 [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    {𝒜 : Set (AntipodalPairs X 5)} {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    (hF𝒜 : Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩ ∈ 𝒜) {ν : AntipodalPairs X 5}
    (hν : IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) ν) :
    ν ∈ qpTargets 𝒜 := by
  obtain ⟨R, G, hR, hRF, hR6, hRG, hGF, rfl⟩ :=
    (CentralAt.isPrismAdjacent_mk_iff hX hfull hc h5 hF _).1 hν
  -- a square `C ≤ R`
  obtain ⟨R₀, rfl⟩ := Face.exists_ofFace_eq F R hRF
  have h3 := (CombEquiv.typeA_ridges (F.isFaceOf.polytopeSet hX) hA).2.2.2 R₀ hR hR6
  obtain ⟨⟨⟨C₀, hC₀R, hC₀, hC₀4⟩⟩, -⟩ := Nat.card_pos_iff.1 (by rw [h3]; norm_num)
  have hCF : F.ofFace C₀ ≤ F := C₀.isFaceOf.isExtreme.subset
  have hCR : F.ofFace C₀ ≤ F.ofFace R₀ := hC₀R
  -- the selected QP ridge `Y ≤ G` through `C`
  obtain ⟨Y, hY, hCY, hYG, -, hYF⟩ := exists_ridge_ne_of_le hX hF G.2 hR hRF hRG hGF hC₀ hCR
  exact ⟨G, rfl, ⟨Y, hY⟩, ⟨⟨Y, hY⟩, rfl, ⟨F, hF⟩, hF𝒜, F.ofFace C₀, hC₀, hC₀4, hCF,
    hK4 _ hC₀ hC₀4 hCF, hCY, hYF⟩, hYG⟩

/-! ### Packet rows (b): disjoint stars -/

/-- **Packet rows (b)**: at `V < 6` the stars of two different source pairs are
disjoint. -/
theorem CentralAt.disjoint_star_of_polygonDefect_lt_six [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (hV : polygonDefect X < 6)
    {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπ' : IsSourcePair π') (hne : π ≠ π') :
    Disjoint (CentralAt.star π) (CentralAt.star π') := by
  obtain ⟨F, rfl, hA⟩ := hπ
  exact CentralAt.disjoint_star_of_selectsK4 hX hfull hc h5 h18 F.2 hA
    (CentralAt.selectsK4_of_polygonDefect_lt_six hX hfull hc h5 h18 F.2 hA hV) hπ' hne.symm

/-- **Packet rows (b)**, `K ≥ 4A`: at `V < 6` a selection `𝒜` has at least `4 * |𝒜|` target
nodes, as the prism neighbours of its members are pairwise disjoint sets of four target nodes. -/
theorem CentralAt.four_mul_ncard_le_ncard_qpTargets_of_polygonDefect_lt_six
    [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) (hV : polygonDefect X < 6)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    4 * 𝒜.ncard ≤ (qpTargets 𝒜).ncard := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  rw [← ncard_biUnion_eq_mul 𝒜.toFinite (f := fun π ↦ {ν | IsPrismAdjacent π ν})
    (fun π hπ ↦ ncard_prismNeighbours hX hfull hc h5 h18 (h𝒜 π hπ))
    fun π hπ π' hπ' hne ↦ (CentralAt.disjoint_star_of_polygonDefect_lt_six hX hfull hc h5 h18 hV
      (h𝒜 π hπ) (h𝒜 π' hπ') hne).mono (subset_insert _ _) (subset_insert _ _)]
  refine ncard_le_ncard (iUnion₂_subset fun π hπ ν hν ↦ ?_)
  obtain ⟨F, rfl, hA⟩ := h𝒜 π hπ
  exact CentralAt.mem_qpTargets_of_selectsK4 hX hfull hc h5 F.2 hA
    (CentralAt.selectsK4_of_polygonDefect_lt_six hX hfull hc h5 h18 F.2 hA hV) hπ hν

/-- **Packet rows (b)**, `5A ≤ t`: at `V < 6` a selection `𝒜` and its pairwise disjoint
stars of five nodes give at least `5 * |𝒜|` antipodal pairs of facets. -/
theorem CentralAt.five_mul_ncard_le_natCard_of_polygonDefect_lt_six [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (hV : polygonDefect X < 6)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    5 * 𝒜.ncard ≤ Nat.card (AntipodalPairs X 5) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  rw [← ncard_univ, ← ncard_biUnion_eq_mul 𝒜.toFinite (f := CentralAt.star)
    (fun π hπ ↦ CentralAt.ncard_star hX hfull hc h5 h18 (h𝒜 π hπ))
    fun π hπ π' hπ' hne ↦ CentralAt.disjoint_star_of_polygonDefect_lt_six hX hfull hc h5 h18 hV
      (h𝒜 π hπ) (h𝒜 π' hπ') hne]
  exact ncard_le_ncard (subset_univ _)

/-! ### Packet rows (c) -/

/-- **Packet rows (c)**, first sentence: at `t ≤ 9` and `V < 6` there is at most one source
pair. -/
theorem CentralAt.natCard_sourcePairs_le_one [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 9)
    (hV : polygonDefect X < 6) : Nat.card {π : AntipodalPairs X 5 // IsSourcePair π} ≤ 1 := by
  have h := CentralAt.five_mul_ncard_le_natCard_of_polygonDefect_lt_six hX hfull hc h5 h18 hV
    (𝒜 := {π : AntipodalPairs X 5 | IsSourcePair π}) fun _ h ↦ h
  rw [show Nat.card {π : AntipodalPairs X 5 // IsSourcePair π} =
    {π : AntipodalPairs X 5 | IsSourcePair π}.ncard from
    Nat.card_coe_set_eq {π : AntipodalPairs X 5 | IsSourcePair π}]
  omega

/-! ### Packet rows (d): two sources on nine nodes -/

/-- **Packet rows (d)**: at `t ≤ 9` and `V < 12` two different source pairs are
prism-adjacent. -/
theorem CentralAt.isPrismAdjacent_of_natCard_le_nine [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 9)
    (hV : polygonDefect X < 12) {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π)
    (hπ' : IsSourcePair π') (hne : π ≠ π') : IsPrismAdjacent π π' := by
  by_contra hnot
  have := CentralAt.twelve_le_polygonDefect_of_ne_of_not_isPrismAdjacent hX hfull hc h5 h18 ht
    hπ hπ' hne hnot
  omega

/-- **Packet rows (d)**: if the source pairs `π` and `π'` are prism-adjacent, the residual
neighbours of `π` and those of `π'` are six distinct nodes. -/
theorem CentralAt.ncard_union_residualNeighbours_eq_six [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π)
    (hπ' : IsSourcePair π') (h : IsPrismAdjacent π π') :
    (CentralAt.residualNeighbours π π' ∪ CentralAt.residualNeighbours π' π).ncard = 6 := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  -- each residual set is `Nb(π) \ {π'}`, of three elements
  have hres : ∀ {π π' : AntipodalPairs X 5}, IsSourcePair π → IsPrismAdjacent π π' →
      (CentralAt.residualNeighbours π π').ncard = 3 := fun {π π'} hπ h ↦ by
    have h4 := ncard_prismNeighbours hX hfull hc h5 h18 hπ
    have h1 := ncard_sdiff_singleton_add_one (s := {ν | IsPrismAdjacent π ν}) h
    change ({ν | IsPrismAdjacent π ν} \ {π'}).ncard = 3
    omega
  have hd : Disjoint (CentralAt.residualNeighbours π π') (CentralAt.residualNeighbours π' π) := by
    rw [Set.disjoint_left]
    rintro ν ⟨h1, -⟩ ⟨h2, -⟩
    exact CentralAt.not_isPrismAdjacent_of_common hX hfull hc h5 h18 hπ h1 h2 h
  rw [ncard_union_eq hd (toFinite _) (toFinite _), hres hπ h, hres hπ' h.symm]

/-- **Packet rows (d)**: at `t ≤ 10` and `V < 12` no residual neighbour of a source pair `π`
with respect to a prism-adjacent source pair `π'` is a source pair. -/
theorem CentralAt.not_isSourcePair_of_mem_residualNeighbours [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 10)
    (hV : polygonDefect X < 12) {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π)
    (hπ' : IsSourcePair π') (h : IsPrismAdjacent π π') {ν : AntipodalPairs X 5}
    (hν : ν ∈ CentralAt.residualNeighbours π π') : ¬ IsSourcePair ν := by
  intro hνs
  have h2 := CentralAt.natCard_sourcePairs_le_two hX hfull hc h5 h18 ht hV
  rw [show Nat.card {π : AntipodalPairs X 5 // IsSourcePair π} =
    {π : AntipodalPairs X 5 | IsSourcePair π}.ncard from
    Nat.card_coe_set_eq {π : AntipodalPairs X 5 | IsSourcePair π}] at h2
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have hsub : ({π, π', ν} : Set (AntipodalPairs X 5)) ⊆ {x | IsSourcePair x} := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have h3 : ({π, π', ν} : Set (AntipodalPairs X 5)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨π, π', ν, h.1, hν.1.1, fun e ↦ hν.2 e.symm, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

end KalaiD5
