/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.CommonSquares
public import LeanPool.KalaiD5.Endpoints.SourceSupports

/-!
# Prism neighbours of a source

Notation: `A = simplexModel 3 ×ˢ simplexModel 1`, `f₀ K = (extremePoints ℝ (K : Set E)).ncard`.

* `IsPrismAdjacent.symm`: prism-adjacency of facet pairs is symmetric.
* `CentralAt.isPrismAdjacent_mk_iff`: for every facet `F` of a centrally symmetric five-polytope,
  the prism neighbours of `{F, -F}` are the nodes of the facets `G ≠ F` through a ridge of `F` with
  six vertices.
* (c) `CentralAt.prismNeighbours_of_source`: a source has exactly four prism neighbours, and no
  two of them are prism-adjacent.
* (d) `CentralAt.not_isPrismAdjacent_of_isSourcePair`, `CentralAt.not_isPrismAdjacent_of_common`:
  no prism triangle contains a source pair, and a node with a prism neighbour in common with a
  source pair is not prism-adjacent to it.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **Source supports (c)**: prism-adjacency of facet pairs is symmetric. -/
theorem IsPrismAdjacent.symm {π π' : AntipodalPairs X 5} (h : IsPrismAdjacent π π') :
    IsPrismAdjacent π' π := by
  obtain ⟨hne, F, G, hF, hG, R, hR, hR6, hRFG⟩ := h
  exact ⟨hne.symm, G, F, hG, hF, R, hR, hR6, by rw [hRFG, inter_comm]⟩

/-! ### Private helpers -/

/-- The antipodal face `-G` of a face `G` of a set centred at `0`. -/
private def negFace (hc : CentralAt 0 X) (G : Face X) : Face X :=
  ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩

/-- The antipode of a facet, as a facet. -/
private def negRk (hc : CentralAt 0 X) (G : {G : Face X // G.rank = 5}) :
    {G : Face X // G.rank = 5} :=
  ⟨negFace hc G.val, (Face.rank_eq_of_coe_eq_neg rfl).trans G.property⟩

private theorem mk_negRk (hc : CentralAt 0 X) (G : {G : Face X // G.rank = 5}) :
    (Quotient.mk (antipodalSetoid X 5) (negRk hc G)) = Quotient.mk _ G :=
  Quotient.sound (Or.inr (neg_neg _).symm)

/-- Two members of the same antipodal pair are equal or antipodal as sets. -/
private theorem coe_eq_or_eq_neg {G H : {G : Face X // G.rank = 5}}
    (h : Quotient.mk (antipodalSetoid X 5) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

namespace CentralAt

/-! ### The general neighbour criterion -/

/-- **Source supports (c)**, general neighbour criterion: for every facet `F` of a centrally
symmetric five-polytope, the node `π` is prism-adjacent to `{F, -F}` iff `π` is the node of a facet
`G ≠ F` through a ridge `R` of `F` with six vertices. -/
theorem isPrismAdjacent_mk_iff (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) {F : Face X} (hF : F.rank = 5) (π : AntipodalPairs X 5) :
    IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) π ↔
      ∃ (R : Face X) (G : {G : Face X // G.rank = 5}), R.rank = 4 ∧ R ≤ F ∧
        (extremePoints ℝ (R : Set E)).ncard = 6 ∧ R ≤ G.val ∧ G.val ≠ F ∧ Quotient.mk _ G = π := by
  constructor
  · rintro ⟨hne, F', G', hF', hG', R, hR, hR6, hRFG⟩
    have hne' : ∀ G : {G : Face X // G.rank = 5}, Quotient.mk _ G = π → G.val ≠ F := fun G hG hGF ↦
      hne (by rw [← hG, show (⟨F, hF⟩ : {G : Face X // G.rank = 5}) = G from Subtype.ext hGF.symm])
    have hRF' : ∀ x ∈ (R : Set E), x ∈ (F'.val : Set E) ∧ x ∈ (G'.val : Set E) := fun x hx ↦
      (Set.ext_iff.1 hRFG x).1 hx
    rcases coe_eq_or_eq_neg hF' with h | h
    · refine ⟨R, G', hR, fun x hx ↦ ?_, hR6, fun x hx ↦ (hRF' x hx).2, hne' G' hG', hG'⟩
      have := (hRF' x hx).1
      rwa [show (F'.val : Set E) = F from h] at this
    · have hmem : ∀ x ∈ (negFace hc R : Set E), -x ∈ (F'.val : Set E) ∧ -x ∈ (G'.val : Set E) :=
        fun x hx ↦ hRF' (-x) hx
      refine ⟨negFace hc R, negRk hc G', (Face.rank_eq_of_coe_eq_neg rfl).trans hR,
        fun x hx ↦ ?_, ?_, fun x hx ↦ (hmem x hx).2, ?_, (mk_negRk hc G').trans hG'⟩
      · have := (hmem x hx).1
        rw [show (F'.val : Set E) = -(F : Set E) from h] at this
        simpa using this
      · change (extremePoints ℝ (-(R : Set E))).ncard = 6
        rw [extremePoints_neg, Set.ncard_neg, hR6]
      · exact hne' _ ((mk_negRk hc G').trans hG')
  · rintro ⟨R, G, hR, hRF, hR6, hRG, hGF, rfl⟩
    have hne : (F : Face X) ≠ G.val := fun h ↦ hGF h.symm
    refine ⟨fun heq ↦ ?_, ⟨F, hF⟩, G, rfl, rfl, R, hR, hR6, ?_⟩
    · rcases coe_eq_or_eq_neg heq with h | h
      · exact hne (SetLike.coe_set_eq.1 h)
      · refine hc.ridge_neighbour_ne_neg hfull (by omega) (F := F) (R := R) (G := G.val)
          (hF.trans h5.symm) (by rw [h5]; omega) hRF hRG ?_
        rw [show (F : Set E) = -(G.val : Set E) from h, neg_neg]
    · exact (Face.coe_inter_eq_of_rank_eq_add_one hX hRF hRG (by omega) (by omega) hne).symm

variable [FiniteDimensional ℝ E]

/-! ### Four independent prism neighbours of a source -/

omit [FiniteDimensional ℝ E] in
/-- `Face.ofFace`: the faces of a face `F` of `X` with a property `q` are counted as faces of `X`
(restated from `SourceSupports.lean`). -/
private theorem natCard_ofFace (F : Face X) {p : Face X → Prop} {q : Face (F : Set E) → Prop}
    (hpq : ∀ K, q K ↔ p (F.ofFace K)) (hp : ∀ K, p K → (K : Set E) ⊆ F) :
    Nat.card {K : Face (F : Set E) // q K} = Nat.card {K : Face X // p K} := by
  refine Nat.card_congr (Equiv.ofBijective (fun K ↦ ⟨F.ofFace K.val, (hpq K.val).1 K.property⟩)
    ⟨fun K L h ↦ Subtype.ext (Face.ofFace_injective F (congrArg Subtype.val h)), fun K ↦ ?_⟩)
  obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq F K.val (hp K.val K.property)
  exact ⟨⟨K', (hpq K').2 (hK' ▸ K.property)⟩, Subtype.ext hK'⟩

omit [FiniteDimensional ℝ E] in
/-- **Source supports (c)**: for two distinct ridges `R ≠ R'` of the source `F` with six
vertices and their targets `G, G'`, each of `G ∩ G'`, `G ∩ -G'`, `-G ∩ G'`, `-G ∩ -G'` has at most
five vertices, by `ncard_extremePoints_inter_ridgeNeighbours` and its signed version. -/
private theorem ncard_extremePoints_le_five (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    {R G R' G' : Face X} (hR : R.rank = 4) (hR' : R'.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hR'6 : (extremePoints ℝ (R' : Set E)).ncard = 6) (hRR' : R ≠ R') (hRF : R ≤ F)
    (hR'F : R' ≤ F) (hG : G.rank = 5) (hG' : G'.rank = 5) (hRG : R ≤ G) (hR'G' : R' ≤ G')
    (hGF : G ≠ F) (hG'F : G' ≠ F) {K : Set E}
    (hK : K = (G : Set E) ∩ G' ∨ K = (G : Set E) ∩ -(G' : Set E) ∨
      K = -(G : Set E) ∩ G' ∨ K = -(G : Set E) ∩ -(G' : Set E)) :
    (extremePoints ℝ K).ncard ≤ 5 := by
  obtain ⟨w, hw, hwF, hwF', -⟩ := (exists_omittedPair_of_source hX hc h18 hA).2
  have h1 := ncard_extremePoints_inter_ridgeNeighbours hX hfull hc h5 h18 hF hA hw hwF hwF' hR hR'
    hR6 hR'6 hRR' hRF hR'F hG hG' hRG hR'G' hGF hG'F
  have h2 := (ncard_extremePoints_inter_neg_ridgeNeighbours hX hfull hc h5 h18 hF hA hw hwF hwF'
    hR hR' hR6 hR'6 hRR' hRF hR'F hG hG' hRG hR'G' hGF hG'F).2
  have hsub : ({w, -w} : Set E) ∩ G ∩ G' ⊆ ({w, -w} : Set E) ∩ G := fun x hx ↦ ⟨hx.1.1, hx.1.2⟩
  have hW : (({w, -w} : Set E) ∩ G ∩ G').ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub (toFinite _)).trans
      (ncard_extremePoints_ridgeNeighbour hX hfull hc h5 h18 hF hA hw hwF hwF' hR hRF hG hRG hGF).2
  rcases hK with rfl | rfl | rfl | rfl
  · omega
  · exact h2
  · rw [show -(G : Set E) ∩ G' = -((G : Set E) ∩ -(G' : Set E)) from Set.ext fun x ↦ by simp,
      extremePoints_neg, Set.ncard_neg]
    exact h2
  · rw [show -(G : Set E) ∩ -(G' : Set E) = -((G : Set E) ∩ G') from Set.ext fun x ↦ by simp,
      extremePoints_neg, Set.ncard_neg]
    omega

omit [FiniteDimensional ℝ E] in
/-- **Source supports (c)**: a source `{F, -F}` has exactly four prism neighbours, and no two
of them are prism-adjacent. The neighbours are the nodes of the targets `G` of the four ridges of
`F` with six vertices (`CombEquiv.typeA_ridges`, `existsUnique_ridge_neighbour`); two distinct such
ridges meet in a square (`PolytopeSet.exists_square_eq_inter_of_typeA`), so their targets give
different nodes (`ridge_neighbour_ne`, `ridge_neighbour_ne_neg`); and the intersections of two
targets and their antipodes have at most five vertices (`ncard_extremePoints_le_five`). -/
theorem prismNeighbours_of_source (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {π : AntipodalPairs X 5 // IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) π} = 4 ∧
      ∀ π π' : AntipodalPairs X 5, IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) π →
        IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) π' → ¬ IsPrismAdjacent π π' := by
  let T := {R : Face X // R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 6 ∧ R ≤ F}
  have hT : Nat.card T = 4 := by
    rw [← (CombEquiv.typeA_ridges (F.isFaceOf.polytopeSet hX) hA).2.1]
    exact (natCard_ofFace F (p := fun K ↦ K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 6 ∧
      K ≤ F) (fun K ↦ ⟨fun h ↦ ⟨h.1, h.2, K.isFaceOf.isExtreme.subset⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩)
      (fun K hK ↦ hK.2.2)).symm
  have hex : ∀ R : T, ∃! G : Face X, G.rank = 5 ∧ R.val ≤ G ∧ G ≠ F := fun R ↦ by
    have := existsUnique_ridge_neighbour hX hfull (by omega : 2 ≤ finrank ℝ E)
      (hF.trans h5.symm) (by rw [h5]; have := R.property.1; omega) R.property.2.2
    simpa [h5] using this
  choose nb hnb hnbu using hex
  have hnb5 : ∀ R : T, (nb R).rank = 5 := fun R ↦ (hnb R).1
  let tgt : T → {G : Face X // G.rank = 5} := fun R ↦ ⟨nb R, hnb5 R⟩
  have hadj : ∀ R : T, IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) (Quotient.mk _ (tgt R)) :=
    fun R ↦ (isPrismAdjacent_mk_iff hX hfull hc h5 hF _).2
      ⟨R.val, tgt R, R.property.1, R.property.2.2, R.property.2.1, (hnb R).2.1, (hnb R).2.2, rfl⟩
  have hsurj : ∀ π, IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) π → ∃ R : T,
      Quotient.mk _ (tgt R) = π := fun π hπ ↦ by
    obtain ⟨R, G, hR, hRF, hR6, hRG, hGF, rfl⟩ := (isPrismAdjacent_mk_iff hX hfull hc h5 hF _).1 hπ
    refine ⟨⟨R, hR, hR6, hRF⟩, ?_⟩
    have : nb ⟨R, hR, hR6, hRF⟩ = G.val := hnbu ⟨R, hR, hR6, hRF⟩ G.val ⟨G.property, hRG,
        hGF⟩ |>.symm
    exact congrArg (Quotient.mk _) (Subtype.ext this)
  have hdistinct : ∀ R R' : T, R ≠ R' → (nb R : Set E) ≠ nb R' ∧ (nb R : Set E) ≠ -(nb R' : Set E)
      := fun R R' hne ↦ by
    obtain ⟨C, -, hC4, hC,
        -⟩ := hX.exists_square_eq_inter_of_typeA hF hA R.property.1 R'.property.1 R.property.2.2
      R'.property.2.2 R.property.2.1 R'.property.2.1 (fun h ↦ hne (Subtype.ext h))
    obtain ⟨x, hx⟩ : (extremePoints ℝ (C : Set E)).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hxC : x ∈ (R.val : Set E) ∩ R'.val := hC ▸ extremePoints_subset hx
    exact hc.ridge_neighbour_ne hX hfull (F := F) (R := R.val) (R' := R'.val) (G := nb R)
      (G' := nb R') (hF.trans h5.symm) ((hnb5 R).trans h5.symm) ((hnb5 R').trans h5.symm)
      (by rw [h5]; have := R.property.1; omega) (by rw [h5]; have := R'.property.1; omega)
      (fun h ↦ hne (Subtype.ext h)) ⟨x,
          hxC⟩ R.property.2.2 R'.property.2.2 (hnb R).2.1 (hnb R').2.1 (hnb R).2.2
      (hnb R').2.2
  refine ⟨?_, ?_⟩
  · have hbij : Function.Bijective (fun R : T ↦
        (⟨Quotient.mk _ (tgt R), hadj R⟩ :
          {π : AntipodalPairs X 5 // IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) π})) := by
      refine ⟨fun R R' h ↦ ?_, fun π' ↦ ?_⟩
      · by_contra hne
        have h : Quotient.mk (antipodalSetoid X 5) (tgt R) = Quotient.mk _ (tgt R') :=
          congrArg Subtype.val h
        have hd := hdistinct R R' hne
        rcases coe_eq_or_eq_neg h with h | h
        · exact hd.1 h
        · exact hd.2 h
      · obtain ⟨π, hπ⟩ := π'
        obtain ⟨R, hR⟩ := hsurj π hπ
        exact ⟨R, Subtype.ext hR⟩
    rw [← hT]
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
  · intro π π' hπ hπ' hadj'
    obtain ⟨R, rfl⟩ := hsurj π hπ
    obtain ⟨R', rfl⟩ := hsurj π' hπ'
    by_cases hRR : R = R'
    · subst hRR
      exact hadj'.1 rfl
    obtain ⟨-, F₁, G₁, hF₁, hG₁, R₁, -, hR₁6, hR₁⟩ := hadj'
    have h5le := ncard_extremePoints_le_five hX hfull hc h5 h18 hF hA R.property.1 R'.property.1
        R.property.2.1
      R'.property.2.1 (fun h ↦ hRR (Subtype.ext h)) R.property.2.2 R'.property.2.2 (hnb5 R)
          (hnb5 R') (hnb R).2.1
      (hnb R').2.1 (hnb R).2.2 (hnb R').2.2 (K := (R₁ : Set E)) ?_
    · omega
    rw [hR₁]
    rcases coe_eq_or_eq_neg hF₁ with a | a <;> rcases coe_eq_or_eq_neg hG₁ with b | b <;>
      rw [a, b]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-! ### (d): no prism triangle through a source pair -/

omit [FiniteDimensional ℝ E] in
/-- **Source supports (d)(i)**: two prism neighbours of a source pair `π` are not
prism-adjacent. -/
theorem not_isPrismAdjacent_of_isSourcePair (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {π π' π'' : AntipodalPairs X 5} (hπ : IsSourcePair π) (h' : IsPrismAdjacent π π')
    (h'' : IsPrismAdjacent π π'') : ¬ IsPrismAdjacent π' π'' := by
  obtain ⟨F, rfl, hA⟩ := hπ
  exact (prismNeighbours_of_source hX hfull hc h5 h18 F.property hA).2 π' π'' h' h''

omit [FiniteDimensional ℝ E] in
/-- **Source supports (d)(ii)**: if `π` is a source pair and `ν` is a prism neighbour of both
`π` and `π'`, then `π` and `π'` are not prism-adjacent. -/
theorem not_isPrismAdjacent_of_common (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {π π' ν : AntipodalPairs X 5} (hπ : IsSourcePair π) (h : IsPrismAdjacent π ν)
    (h' : IsPrismAdjacent π' ν) : ¬ IsPrismAdjacent π π' := fun hππ' ↦
  not_isPrismAdjacent_of_isSourcePair hX hfull hc h5 h18 hπ hππ' h h'

end CentralAt

end KalaiD5
