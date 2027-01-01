/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.NontriangularOrbits
public import LeanPool.KalaiD5.Endpoints.FourTargetStarCount
public import LeanPool.KalaiD5.Endpoints.SourceNeighbours

/-!
# Independent sources cost twelve

Notation: `A = simplexModel 3 ×ˢ simplexModel 1`, `V = polygonDefect X`, `t = Nat.card
(AntipodalPairs X 5)`, `mk = Quotient.mk (antipodalSetoid X 5)`, and `N F` is the number of
nontriangular squares of the facet `F`.

* `CentralAt.twelve_le_polygonDefect_of_not_isPrismAdjacent` (a): two distinct source pairs, named
  by facets `F, G` of type `A` that do not select a `K₄`, which are not prism-adjacent, give
  `V ≥ 12`.
* `CentralAt.natCard_sourcePairs_le_two` (b): if `t ≤ 10` and `V < 12`, there are at most two
  source pairs.

Proof of (a): the pairs share `c ∈ {0, 2}` square orbits
(`ncard_commonSquares_of_not_isPrismAdjacent`).
If `c = 0`, `N F ≥ 3` and `N G ≥ 3` (`three_le_natCard_nontriangular`). If `c = 2`, a common orbit
gives a square of `F` in `G` or in `-G` (replace `G` by `-G`); then `F ∩ G` and `F ∩ -G` are
disjoint
squares of `F` (`inter_eq_square_of_not_prism`), nontriangular by
`four_le_orbitFacetMult_of_mem_commonSquares`, and so are `F ∩ G` and `-(F ∩ -G)` in `G`; so
`N F ≥ 4` and `N G ≥ 4` (`four_le_natCard_nontriangular`). In both cases
`two_mul_natCard_nontriangular_add_le` gives `V ≥ 12`. Proof of (b): three source pairs; if a facet
selects a `K₄`, `natCard_sourcePairs_le_two_of_selectsK4` bounds them; otherwise two of them are not
prism-adjacent (`not_isPrismAdjacent_of_isSourcePair`) and (a) applies. No hypothesis supplies a
count.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

/-! ### Private helpers -/

/-- The antipodal face `-G` of a face `G` of a set centred at `0`. -/
private def negFace (hc : CentralAt 0 X) (G : Face X) : Face X :=
  ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩

/-- The antipode of a face of rank `k`, as a member of `{G : Face X // G.rank = k}`. -/
private def negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    {G : Face X // G.rank = k} :=
  ⟨negFace hc G.val, (Face.rank_eq_of_coe_eq_neg rfl).trans G.property⟩

private theorem mk_negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    (Quotient.mk (antipodalSetoid X k) (negRk hc G)) = Quotient.mk _ G :=
  Quotient.sound (Or.inr (neg_neg _).symm)

/-- Two members of the same antipodal pair are equal or antipodal as sets. -/
private theorem coe_eq_or_eq_neg {k : ℕ} {G H : {G : Face X // G.rank = k}}
    (h : Quotient.mk (antipodalSetoid X k) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-- A square orbit contained in the pair `{H, -H}` has a lift contained in `H`. -/
private theorem exists_lift (hc : CentralAt 0 X) {σ : AntipodalPairs X 3}
    {H : {F : Face X // F.rank = 5}} (h : SquareIn σ (Quotient.mk _ H)) :
    ∃ D : {C : Face X // C.rank = 3}, Quotient.mk _ D = σ ∧
      (extremePoints ℝ (D.val : Set E)).ncard = 4 ∧ D.val ≤ H.val := by
  obtain ⟨C, F, rfl, hF, h4, hle⟩ := h
  rcases coe_eq_or_eq_neg hF with h | h
  · refine ⟨C, rfl, h4, fun x hx ↦ ?_⟩
    change x ∈ (H.val : Set E)
    rw [← h]
    exact hle hx
  · refine ⟨negRk hc C, mk_negRk hc C, ?_, fun x hx ↦ ?_⟩
    · change (extremePoints ℝ (-(C.val : Set E))).ncard = 4
      rw [extremePoints_neg, Set.ncard_neg, h4]
    · have : -x ∈ (F.val : Set E) := hle (show -x ∈ (C.val : Set E) from hx)
      rw [h] at this
      simpa using this

/-- The case `c = 2` of (a), at the face level: two source facets `F, G`, not prism-adjacent and
sharing at most two square orbits, with a common square `D ≤ F`, `D ≤ G`, give `V ≥ 12`. -/
private theorem twelve_le_of_common_square [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F G D : Face X} (hF : F.rank = 5) (hG : G.rank = 5)
    (hFA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hGA : CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hne : Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩ ≠ Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩)
    (hnot : ¬ IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩)
      (Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩))
    (hc2 : (commonSquares (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩)
      (Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩)).ncard ≤ 2)
    (hD : D.rank = 3) (hD4 : (extremePoints ℝ (D : Set E)).ncard = 4) (hDF : D ≤ F)
    (hDG : D ≤ G) : 12 ≤ polygonDefect X := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hFX := F.coe_ne_of_rank_eq_finrank (hF.trans hd.symm) (by omega)
  have hGX := G.coe_ne_of_rank_eq_finrank (hG.trans hd.symm) (by omega)
  have hπ : IsSourcePair (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) := ⟨⟨F, hF⟩, rfl, hFA⟩
  have hπ' : IsSourcePair (Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩) := ⟨⟨G, hG⟩, rfl, hGA⟩
  obtain ⟨hI₁, C', hC', hC'4, hI₂⟩ := inter_eq_square_of_not_prism hX hfull hc h5 h18 hF hG hFA hGA
    (fun e ↦ hne (Quotient.sound (Or.inl (congrArg SetLike.coe e))))
    (fun R hR hR6 ↦ ⟨fun e ↦ hnot ⟨hne, ⟨F, hF⟩, ⟨G, hG⟩, rfl, rfl, R, hR, hR6, e⟩,
      fun e ↦ hnot ⟨hne, ⟨F, hF⟩, negRk hc ⟨G, hG⟩, rfl, mk_negRk hc ⟨G, hG⟩, R, hR, hR6, e⟩⟩)
    hD hD4 hDF hDG
  have hC'F : C' ≤ F := fun x hx ↦ (show x ∈ (F : Set E) ∩ -(G : Set E) from hI₂ ▸ hx).1
  -- the antipode of `C'` is a square of `G`
  have hBG : negFace hc C' ≤ G := fun x hx ↦ by
    have : -x ∈ (F : Set E) ∩ -(G : Set E) := hI₂ ▸ (show -x ∈ (C' : Set E) from hx)
    simpa using this.2
  have hB4 : (extremePoints ℝ ((negFace hc C' : Face X) : Set E)).ncard = 4 := by
    change (extremePoints ℝ (-(C' : Set E))).ncard = 4
    rw [extremePoints_neg, Set.ncard_neg, hC'4]
  have hB : (negFace hc C').rank = 3 := (Face.rank_eq_of_coe_eq_neg rfl).trans hC'
  -- both `D` and `C'` lie in the common orbits, so they are nontriangular
  have hDσ : Quotient.mk (antipodalSetoid X 3) ⟨D, hD⟩ ∈
      commonSquares (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩)
        (Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩) :=
    ⟨⟨⟨D, hD⟩, ⟨F, hF⟩, rfl, rfl, hD4, hDF⟩, ⟨⟨D, hD⟩, ⟨G, hG⟩, rfl, rfl, hD4, hDG⟩⟩
  have hC'σ : Quotient.mk (antipodalSetoid X 3) ⟨C', hC'⟩ ∈
      commonSquares (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩)
        (Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩) :=
    ⟨⟨⟨C', hC'⟩, ⟨F, hF⟩, rfl, rfl, hC'4, hC'F⟩,
      ⟨negRk hc ⟨C', hC'⟩, ⟨G, hG⟩, mk_negRk hc ⟨C', hC'⟩, rfl, hB4, hBG⟩⟩
  have hqD : facetMult X (D : Set E) ≠ 3 := by
    have := four_le_orbitFacetMult_of_mem_commonSquares hX hfull hc h5 h18 hπ hπ' hne hDσ
    rw [orbitFacetMult_mk hc] at this
    exact fun h ↦ by simp only [h] at this; omega
  have hqC' : facetMult X (C' : Set E) ≠ 3 := by
    have := four_le_orbitFacetMult_of_mem_commonSquares hX hfull hc h5 h18 hπ hπ' hne hC'σ
    rw [orbitFacetMult_mk hc] at this
    exact fun h ↦ by simp only [h] at this; omega
  have hqB : facetMult X ((negFace hc C' : Face X) : Set E) ≠ 3 := by
    change facetMult X (-(C' : Set E)) ≠ 3
    rw [facetMult_neg hc]
    exact hqC'
  -- disjointness
  have hdisj : Disjoint (D : Set E) (C' : Set E) := by
    rw [← hI₁, hI₂]
    exact hc.disjoint_inter_inter_neg F hGX
  have hdisj' : Disjoint (D : Set E) ((negFace hc C' : Face X) : Set E) := by
    refine Set.disjoint_left.2 fun x hxD hxB ↦ ?_
    have h3 : -x ∈ (F : Set E) := hC'F (show -x ∈ (C' : Set E) from hxB)
    exact (hc.inter_neg_eq_empty F.isFaceOf hFX).subset ⟨hDF hxD, (show x ∈ -(F : Set E) from h3)⟩
  have h4F := four_le_natCard_nontriangular hX hfull hc h5 h18 hF hFA hD hC' hD4 hC'4 hDF hC'F
    hdisj hqD hqC'
  have h4G := four_le_natCard_nontriangular hX hfull hc h5 h18 hG hGA hD hB hD4 hB4 hDG hBG
    hdisj' hqD hqB
  have h12 := two_mul_natCard_nontriangular_add_le hX hfull hc h5 hF hG
  omega

/-- Two distinct source pairs, named by source facets that do not select a `K₄`, which are not
prism-adjacent: `V ≥ 12`. -/
private theorem twelve_le_of_sourcePairs [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F G : Face X} (hF : F.rank = 5) (hG : G.rank = 5)
    (hFA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hGA : CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hFK : ¬ SelectsK4 F)
    (hGK : ¬ SelectsK4 G)
    (hne : Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩ ≠ Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩)
    (hnot : ¬ IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩)
      (Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩)) : 12 ≤ polygonDefect X := by
  have hπ : IsSourcePair (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) := ⟨⟨F, hF⟩, rfl, hFA⟩
  have hπ' : IsSourcePair (Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩) := ⟨⟨G, hG⟩, rfl, hGA⟩
  have hNO := two_mul_natCard_nontriangular_add_le hX hfull hc h5 hF hG
  rcases ncard_commonSquares_of_not_isPrismAdjacent hX hfull hc h5 h18 hπ hπ' hne hnot with
    h0 | h2
  · have h3F := three_le_natCard_nontriangular hX hfull hc h5 h18 hF hFA hFK
    have h3G := three_le_natCard_nontriangular hX hfull hc h5 h18 hG hGA hGK
    omega
  · obtain ⟨σ, hσ⟩ := nonempty_of_ncard_ne_zero (s := commonSquares
      (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) (Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩))
      (by omega)
    obtain ⟨D, rfl, hD4, hDF⟩ := exists_lift hc (H := ⟨F, hF⟩) hσ.1
    obtain ⟨D', hD', -, hD'G⟩ := exists_lift hc (H := ⟨G, hG⟩) hσ.2
    rcases coe_eq_or_eq_neg hD'.symm with h | h
    · exact twelve_le_of_common_square hX hfull hc h5 h18 hF hG hFA hGA hne hnot h2.le D.property
          hD4 hDF
        (by
          change (D.val : Set E) ⊆ G
          rwa [h])
    · -- the common square lies in `-G`: replace `G` by `-G`
      have hn : Quotient.mk (antipodalSetoid X 5) (negRk hc ⟨G, hG⟩) =
          Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩ := mk_negRk hc ⟨G, hG⟩
      refine twelve_le_of_common_square hX hfull hc h5 h18 hF (negRk hc ⟨G, hG⟩).property hFA
        ((isSourcePair_mk_iff (negRk hc ⟨G, hG⟩)).1 (by rw [hn]; exact hπ'))
        (by rw [hn]; exact hne) (by rw [hn]; exact hnot) (by rw [hn]; exact h2.le) D.property hD4
            hDF ?_
      change (D.val : Set E) ⊆ -(G : Set E)
      rw [h]
      exact Set.neg_subset_neg.2 hD'G

/-- **Independent sources (a)**: if two distinct source pairs, named by facets `F, G` of type
`Δ₃ × Δ₁` that do not select a `K₄`, are not prism-adjacent, then the polygon defect is at least
`12`. The pairs share `0` or `2` square orbits (common squares (c)); each source has at least
three nontriangular squares, or four in the case of two shared orbits, and
the nontriangular-orbit count (d) gives `V ≥ 2 (3 + 3) = 12` or `V ≥ 2 (4 + 4 - 2) = 12`. -/
theorem twelve_le_polygonDefect_of_not_isPrismAdjacent [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F G : Face X} (hF : F.rank = 5) (hG : G.rank = 5)
    (hFA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hGA : CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hFK : ¬ SelectsK4 F)
    (hGK : ¬ SelectsK4 G)
    (hne : Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩ ≠ Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩)
    (hnot : ¬ IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩)
      (Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩)) : 12 ≤ polygonDefect X :=
  twelve_le_of_sourcePairs hX hfull hc h5 h18 hF hG hFA hGA hFK hGK hne hnot

/-- **Independent sources (b)**: if `t ≤ 10` and `V < 12`, there are at most two source pairs.
With three distinct source pairs: if a facet representative selects a `K₄`,
`CentralAt.natCard_sourcePairs_le_two_of_selectsK4` allows at most two; otherwise two of the three
are not prism-adjacent (two prism neighbours of a source pair are not prism-adjacent), and (a)
contradicts `V < 12`. -/
theorem natCard_sourcePairs_le_two [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (ht : Nat.card (AntipodalPairs X 5) ≤ 10)
    (hV : polygonDefect X < 12) : Nat.card {π : AntipodalPairs X 5 // IsSourcePair π} ≤ 2 := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  by_contra hlt
  rw [not_le] at hlt
  -- no facet representative of a source pair selects a `K₄`
  have hK : ∀ F : {F : Face X // F.rank = 5}, IsSourcePair (Quotient.mk (antipodalSetoid X 5) F) →
      ¬ SelectsK4 F.val := fun F hF hK4 ↦ by
    have := natCard_sourcePairs_le_two_of_selectsK4 hX hfull hc h5 h18 F.property
      ((isSourcePair_mk_iff F).1 hF) hK4 ht
    omega
  -- two source pairs that are not prism-adjacent give `V ≥ 12`
  have key : ∀ π π' : AntipodalPairs X 5, IsSourcePair π → IsSourcePair π' → π ≠ π' →
      ¬ IsPrismAdjacent π π' → False := by
    intro π π' hπ hπ' hne hnot
    obtain ⟨F, rfl⟩ := Quotient.exists_rep π
    obtain ⟨G, rfl⟩ := Quotient.exists_rep π'
    have := twelve_le_polygonDefect_of_not_isPrismAdjacent hX hfull hc h5 h18 F.property G.property
      ((isSourcePair_mk_iff F).1 hπ) ((isSourcePair_mk_iff G).1 hπ') (hK F hπ) (hK G hπ') hne hnot
    omega
  replace hlt : 2 < {π : AntipodalPairs X 5 | IsSourcePair π}.ncard := by
    rw [← Nat.card_coe_set_eq]; exact hlt
  rw [Set.two_lt_ncard_iff (Set.toFinite _)] at hlt
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := hlt
  by_cases h1 : IsPrismAdjacent a b
  · by_cases h2 : IsPrismAdjacent a c
    · exact key b c hb hc' hbc (not_isPrismAdjacent_of_isSourcePair hX hfull hc h5 h18 ha h1 h2)
    · exact key a c ha hc' hac h2
  · exact key a b ha hb hab h1

end CentralAt

end KalaiD5
