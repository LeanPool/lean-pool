/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceCapacity
public import LeanPool.KalaiD5.Endpoints.IndependentSources
public import LeanPool.KalaiD5.Endpoints.TetraNeighbours
public import LeanPool.KalaiD5.Endpoints.NontriangularOrbits
public import LeanPool.KalaiD5.Endpoints.CommonSquares

/-!
# The source--defect envelope, first half

Notation: `t = Nat.card (AntipodalPairs X 5)`, `V = polygonDefect X`, a selection `𝒜` is a set of
source pairs and `A = 𝒜.ncard`. `X` is a full-dimensional five-polytope centred at `0` with `18`
vertices.

* `CentralAt.nine_le_natCard_of_isPrismAdjacent`: two prism-adjacent source pairs give
  `t ≥ 9`: the eight prism neighbours of the two pairs, and the node of a tetrahedral neighbour.
* `CentralAt.six_le_polygonDefect_of_isPrismAdjacent` and
  `CentralAt.twelve_le_polygonDefect_of_ne_of_not_isPrismAdjacent`: the two pair costs.
* `CentralAt.twelve_le_polygonDefect_of_three_le_ncard`: three selected pairs on `t ≤ 10` give
  `V ≥ 12`.
* `CentralAt.source_envelope_three_mul` and `CentralAt.source_envelope_of_natCard_le_eight` with
  their `_sourcePairs` instances: source envelope (a) and (b).
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

/-! ### Private helpers -/

/-- The ninth node: `G` is the source across the ridge `R ≤ F` with six vertices, `H` the
neighbour of `F` across the ridge `T ≤ F` with four vertices; then the node of `H` is not a prism
neighbour of the node of `G`. -/
private theorem not_isPrismAdjacent_of_tetraRidge_of_prismRidge
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F G R T H : Face X} (hF : F.rank = 5)
    (hG : G.rank = 5) (hH : H.rank = 5)
    (hFA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hGA : CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hR : R.rank = 4)
    (hRF : R ≤ F) (hRG : R ≤ G) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) (hGF : G ≠ F)
    (hT : T.rank = 4) (hT4 : (extremePoints ℝ (T : Set E)).ncard = 4) (hTF : T ≤ F)
    (hTH : T ≤ H) (hHF : H ≠ F)
    (hHπ : (Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩ : AntipodalPairs X 5) ≠
      Quotient.mk _ ⟨F, hF⟩) :
    ¬ IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩) (Quotient.mk _ ⟨H, hH⟩) := by
  intro h
  obtain ⟨S, D, hS, hSG, hS6, hSD, hDG, hDH⟩ := (isPrismAdjacent_mk_iff hX hfull hc h5 hG _).1 h
  have hSR : S ≠ R := by
    rintro rfl
    have hDF : D.val = F := (existsUnique_ridge_neighbour hX hfull (by omega) (F := G) (R := S)
      (hG.trans h5.symm) (by rw [h5]; omega) hSG).unique ⟨D.property.trans h5.symm, hSD, hDG⟩
      ⟨hF.trans h5.symm, hRF, hGF.symm⟩
    apply hHπ
    rw [← hDH]
    exact congrArg _ (Subtype.ext hDF)
  obtain ⟨Q, -, hQ4, hQ, -⟩ :=
    hX.exists_square_eq_inter_of_typeA hG hGA hR hS hRG hSG hR6 hS6 hSR.symm
  -- `f₀(R ∩ T) = 3`: type A tetrahedra (b) in the face `F`
  have h3 : (extremePoints ℝ ((R : Set E) ∩ T)).ncard = 3 := by
    obtain ⟨R', rfl⟩ := Face.exists_ofFace_eq F R hRF
    obtain ⟨T', rfl⟩ := Face.exists_ofFace_eq F T hTF
    exact (CombEquiv.typeA_tetrahedra (F.isFaceOf.polytopeSet hX) hFA).2 R' T' hR hR6 hT hT4
  have hFG : (F : Set E) ∩ G = R :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hRF hRG (by omega) (by omega) hGF.symm
  have hGD : (G : Set E) ∩ D.val = S :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hSG hSD (by omega) (by omega) hDG.symm
  have hFH : (F : Set E) ∩ H = T :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hTF hTH (by omega) (by omega) hHF.symm
  rcases (Quotient.exact hDH.symm : (D.val : Set E) = H ∨ (D.val : Set E) =
      -(H : Set E)) with hD | hD
  · -- `D = H`: then `R ∩ S = F ∩ G ∩ H = R ∩ T`, a square with three vertices
    have hRS : (R : Set E) ∩ S = (R : Set E) ∩ T := by
      rw [← hFG, ← hGD, ← hFH, hD]
      ext x
      simp only [Set.mem_inter_iff]
      tauto
    rw [← hRS, ← hQ, hQ4] at h3
    omega
  · -- `D = -H`: `V(R ∩ T) ⊆ H` and `V(S) ⊆ -H` are disjoint in the eight vertices of `G`
    have hG8 := (exists_omittedPair_of_source hX hc h18 hGA).1
    have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
      rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
    have hHe := hc.inter_neg_eq_empty H.isFaceOf
      (H.coe_ne_of_rank_eq_finrank (hH.trans hd.symm) (by omega))
    have hdisj : Disjoint (extremePoints ℝ ((R : Set E) ∩ T)) (extremePoints ℝ (S : Set E)) := by
      rw [Set.disjoint_left]
      intro x hx hxS
      have hxH : x ∈ (H : Set E) := hTH (extremePoints_subset hx).2
      have hxD : x ∈ (D.val : Set E) := hSD (extremePoints_subset hxS)
      rw [hD] at hxD
      exact Set.eq_empty_iff_forall_notMem.1 hHe x ⟨hxH, hxD⟩
    have hsub : extremePoints ℝ ((R : Set E) ∩ T) ∪ extremePoints ℝ (S : Set E) ⊆
        extremePoints ℝ (G : Set E) := by
      rintro x (hx | hx)
      · exact (Set.ext_iff.1 G.isFaceOf.extremePoints_eq x).2 ⟨hRG (extremePoints_subset hx).1,
          ((Set.ext_iff.1 (R.isFaceOf.inter T.isFaceOf).extremePoints_eq x).1 hx).2⟩
      · exact (Set.ext_iff.1 G.isFaceOf.extremePoints_eq x).2 ⟨hSG (extremePoints_subset hx),
          ((Set.ext_iff.1 S.isFaceOf.extremePoints_eq x).1 hx).2⟩
    have hfinG : (extremePoints ℝ (G : Set E)).Finite :=
      (G.isFaceOf.polytopeSet hX).extremePoints_finite
    have hu := Set.ncard_union_eq hdisj (hfinG.subset fun x hx ↦ hsub (Or.inl hx))
      (hfinG.subset fun x hx ↦ hsub (Or.inr hx))
    have hle := Set.ncard_le_ncard hsub hfinG
    omega

/-- A nonempty selection `𝒜` on `t ≤ 10` nodes has `A + 5 ≤ t` (source capacity). -/
private theorem ncard_add_five_le_or_eq_zero (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 10)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    (𝒜.ncard : ℤ) + 5 ≤ Nat.card (AntipodalPairs X 5) ∨ 𝒜.ncard = 0 := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨π, hπ⟩
  · exact Or.inr (Set.ncard_empty _)
  · left
    have hcap := source_capacity hX hfull hc h5 h18 ht ⟨π, h𝒜 π hπ⟩
    rw [show Nat.card {π : AntipodalPairs X 5 // IsSourcePair π} =
      {π : AntipodalPairs X 5 | IsSourcePair π}.ncard from
      Nat.card_coe_set_eq {π : AntipodalPairs X 5 | IsSourcePair π}] at hcap
    have hsub : 𝒜.ncard ≤ {π : AntipodalPairs X 5 | IsSourcePair π}.ncard :=
      Set.ncard_le_ncard (fun π hπ ↦ h𝒜 π hπ) (Set.toFinite _)
    omega

/-! ### Public declarations -/

/-- **Adjacent sources nine**: two prism-adjacent source pairs need nine nodes. The
eight prism neighbours of the two pairs and the node of a tetrahedral neighbour of a facet are
nine distinct nodes. -/
theorem nine_le_natCard_of_isPrismAdjacent (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π)
    (hπ' : IsSourcePair π') (h : IsPrismAdjacent π π') : 9 ≤ Nat.card (AntipodalPairs X 5) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  obtain ⟨F, rfl⟩ := Quotient.exists_rep π
  have hFA := (isSourcePair_mk_iff F).1 hπ
  obtain ⟨R, G, hR, hRF, hR6, hRG, hGF,
      rfl⟩ := (isPrismAdjacent_mk_iff hX hfull hc h5 F.property _).1 h
  have hGA := (isSourcePair_mk_iff G).1 hπ'
  -- a tetrahedral ridge `T` of `F` and the neighbour `H` of `F` across it
  have hFX := F.val.isFaceOf.polytopeSet hX
  obtain ⟨h8, -⟩ := exists_omittedPair_of_source hX hc h18 hFA
  obtain ⟨x, hx⟩ : (extremePoints ℝ (F.val : Set E)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨T', hT', hT4, -⟩ := (CombEquiv.typeA_tetrahedra hFX hFA).1 x hx
  set T : Face X := F.val.ofFace T' with hTdef
  have hTF : T ≤ F.val := fun y hy ↦ T'.isFaceOf.isExtreme.subset hy
  have hT : T.rank = 4 := hT'
  obtain ⟨H, ⟨hH, hTH, hHF⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega)
    (F.property.trans h5.symm) (by rw [h5]; omega) hTF
  rw [h5] at hH
  obtain ⟨hne, hnadj⟩ :=
      mk_ne_and_not_isPrismAdjacent_of_tetraRidge hX hfull hc h5 F.property hFA hT
    hT4 hTF hH hTH hHF
  have hnadj' := not_isPrismAdjacent_of_tetraRidge_of_prismRidge hX hfull hc h5 h18 F.property
      G.property hH
    hFA hGA hR hRF hRG hR6 hGF hT hT4 hTF hTH hHF hne
  -- the eight prism neighbours and the ninth node
  set τ : AntipodalPairs X 5 := Quotient.mk _ ⟨H, hH⟩ with hτdef
  set N := {ν : AntipodalPairs X 5 | IsPrismAdjacent (Quotient.mk _ F) ν} with hNdef
  set N' := {ν : AntipodalPairs X 5 | IsPrismAdjacent (Quotient.mk _ G) ν} with hN'def
  have hN : N.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]; exact (prismNeighbours_of_source hX hfull hc h5 h18 F.property
        hFA).1
  have hN' : N'.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]; exact (prismNeighbours_of_source hX hfull hc h5 h18 G.property
        hGA).1
  have hdisj : Disjoint N N' := Set.disjoint_left.2 fun ν h1 h2 ↦
    not_isPrismAdjacent_of_common hX hfull hc h5 h18 hπ h1 h2 h
  have hτ : τ ∉ N ∪ N' := by
    rintro (h1 | h2)
    · exact hnadj h1
    · exact hnadj' h2
  have hcard : (insert τ (N ∪ N')).ncard = 9 := by
    rw [Set.ncard_insert_of_notMem hτ, Set.ncard_union_eq hdisj, hN, hN']
  calc 9 = _ := hcard.symm
    _ ≤ (Set.univ : Set (AntipodalPairs X 5)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = _ := Set.ncard_univ _

/-- **Two source costs (a)**: two prism-adjacent source pairs give `V ≥ 6`. -/
theorem six_le_polygonDefect_of_isPrismAdjacent [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π)
    (hπ' : IsSourcePair π') (h : IsPrismAdjacent π π') : 6 ≤ polygonDefect X := by
  have h3 := ncard_commonSquares_of_isPrismAdjacent hX hfull hc h5 hπ h
  have hV := two_mul_ncard_le_polygonDefect hX hfull hc h5 (commonSquares π π') fun σ hσ ↦
    ⟨by obtain ⟨⟨C, -, hC, -, hC4, -⟩, -⟩ := hσ; exact ⟨C, hC, hC4⟩,
      four_le_orbitFacetMult_of_mem_commonSquares hX hfull hc h5 h18 hπ hπ' h.1 hσ⟩
  rw [h3] at hV
  push_cast at hV
  linarith

/-- **Two source costs (b)**: on at most nine nodes, two distinct source pairs that are not
prism-adjacent give `V ≥ 12`. -/
theorem twelve_le_polygonDefect_of_ne_of_not_isPrismAdjacent [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 9)
    {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπ' : IsSourcePair π') (hne : π ≠ π')
    (hnot : ¬ IsPrismAdjacent π π') : 12 ≤ polygonDefect X := by
  obtain ⟨F, rfl⟩ := Quotient.exists_rep π
  obtain ⟨G, rfl⟩ := Quotient.exists_rep π'
  have hK : ∀ K : {K : Face X // K.rank = 5},
      CombEquiv (K.val : Set E) (simplexModel 3 ×ˢ simplexModel 1) → ¬ SelectsK4 K.val :=
    fun K hKA hK4 ↦ hne ((eq_mk_of_selectsK4 hX hfull hc h5 h18 K.property hKA hK4 ht hπ).trans
      (eq_mk_of_selectsK4 hX hfull hc h5 h18 K.property hKA hK4 ht hπ').symm)
  have hFA := (isSourcePair_mk_iff F).1 hπ
  have hGA := (isSourcePair_mk_iff G).1 hπ'
  exact twelve_le_polygonDefect_of_not_isPrismAdjacent hX hfull hc h5 h18 F.property G.property hFA
      hGA
    (hK F hFA) (hK G hGA) hne hnot

/-- **Three sources nine (b)** for a selection `𝒜`: on at most ten nodes, three selected
source pairs give `V ≥ 12`. This is the step "three selected pairs" of the proof of
source envelope. -/
theorem twelve_le_polygonDefect_of_three_le_ncard [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 10)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    3 ≤ 𝒜.ncard → 12 ≤ polygonDefect X := by
  intro h3
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have hsub : 𝒜.ncard ≤ {π : AntipodalPairs X 5 | IsSourcePair π}.ncard :=
    Set.ncard_le_ncard (fun π hπ ↦ h𝒜 π hπ) (Set.toFinite _)
  by_contra hV
  have h2 := natCard_sourcePairs_le_two hX hfull hc h5 h18 ht (by omega)
  rw [show Nat.card {π : AntipodalPairs X 5 // IsSourcePair π} =
    {π : AntipodalPairs X 5 | IsSourcePair π}.ncard from
      Nat.card_coe_set_eq {π : AntipodalPairs X 5 | IsSourcePair π}] at h2
  omega

/-- **Source envelope (a)**, for a selection `𝒜`: on at most nine nodes, `A ≤ 4`, `V ≥ 3A`
when `A ≥ 2`, and `V < 3A` forces `A ≤ 1`. -/
theorem source_envelope_three_mul [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 9)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    𝒜.ncard ≤ 4 ∧ (2 ≤ 𝒜.ncard → 3 * (𝒜.ncard : ℤ) ≤ polygonDefect X) ∧
      (polygonDefect X < 3 * (𝒜.ncard : ℤ) → 𝒜.ncard ≤ 1) := by
  have h4 : 𝒜.ncard ≤ 4 := by
    rcases ncard_add_five_le_or_eq_zero hX hfull hc h5 h18 (by omega) h𝒜 with h | h <;> omega
  have h2 : 2 ≤ 𝒜.ncard → 3 * (𝒜.ncard : ℤ) ≤ polygonDefect X := fun h2 ↦ by
    by_cases h3 : 3 ≤ 𝒜.ncard
    · have h12 := twelve_le_polygonDefect_of_three_le_ncard hX hfull hc h5 h18 (by omega) h𝒜 h3
      have : (𝒜.ncard : ℤ) ≤ 4 := by exact_mod_cast h4
      linarith
    · obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 (by omega : 𝒜.ncard = 2)
      rw [Set.ncard_pair hab]
      have ha := h𝒜 a (by simp)
      have hb := h𝒜 b (by simp)
      by_cases hadj : IsPrismAdjacent a b
      · have := six_le_polygonDefect_of_isPrismAdjacent hX hfull hc h5 h18 ha hb hadj
        push_cast
        linarith
      · have := twelve_le_polygonDefect_of_ne_of_not_isPrismAdjacent hX hfull hc h5 h18 ht ha hb
          hab hadj
        push_cast
        linarith
  refine ⟨h4, h2, fun hV ↦ ?_⟩
  by_contra h1
  have := h2 (by omega)
  omega

/-- **Source envelope (b)**, for a selection `𝒜`: on at most eight nodes, `A ≤ 3`, and
`A ≥ 2` gives `V ≥ 12`. -/
theorem source_envelope_of_natCard_le_eight [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 8)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    𝒜.ncard ≤ 3 ∧ (2 ≤ 𝒜.ncard → 12 ≤ polygonDefect X) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  refine ⟨?_, fun h2 ↦ ?_⟩
  · rcases ncard_add_five_le_or_eq_zero hX hfull hc h5 h18 (by omega) h𝒜 with h | h <;> omega
  · obtain ⟨a, b, ha, hb, hab⟩ :=
      (Set.one_lt_ncard_iff (s := 𝒜) (Set.toFinite _)).1 (by omega)
    have hnot : ¬ IsPrismAdjacent a b := fun h ↦ by
      have := nine_le_natCard_of_isPrismAdjacent hX hfull hc h5 h18 (h𝒜 a ha) (h𝒜 b hb) h
      omega
    exact twelve_le_polygonDefect_of_ne_of_not_isPrismAdjacent hX hfull hc h5 h18 (by omega)
      (h𝒜 a ha) (h𝒜 b hb) hab hnot

/-- **Source envelope (a)** for the set of all source pairs, the form of step (R6) of
`StrictRow(18,18)`. -/
theorem source_envelope_three_mul_sourcePairs [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 9) :
    {π : AntipodalPairs X 5 | IsSourcePair π}.ncard ≤ 4 ∧
      (2 ≤ {π : AntipodalPairs X 5 | IsSourcePair π}.ncard →
        3 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) ≤ polygonDefect X) ∧
      (polygonDefect X < 3 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) →
        {π : AntipodalPairs X 5 | IsSourcePair π}.ncard ≤ 1) :=
  source_envelope_three_mul hX hfull hc h5 h18 ht fun _ h ↦ h

/-- **Source envelope (b)** for the set of all source pairs, the form of the row
`(16,18)`. -/
theorem source_envelope_of_natCard_le_eight_sourcePairs [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 8) :
    {π : AntipodalPairs X 5 | IsSourcePair π}.ncard ≤ 3 ∧
      (2 ≤ {π : AntipodalPairs X 5 | IsSourcePair π}.ncard → 12 ≤ polygonDefect X) :=
  source_envelope_of_natCard_le_eight hX hfull hc h5 h18 ht fun _ h ↦ h

end CentralAt

end KalaiD5
