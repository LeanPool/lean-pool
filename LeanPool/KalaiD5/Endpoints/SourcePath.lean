/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.NontriangularOrbits
public import LeanPool.KalaiD5.Endpoints.SourceNeighbours
public import LeanPool.KalaiD5.Endpoints.SourceMatching

/-!
# A source path costs sixteen

Notation: `A = simplexModel 3 ×ˢ simplexModel 1`, `f₀ K = (extremePoints ℝ (K : Set E)).ncard`,
`mk = Quotient.mk (antipodalSetoid X 5)`, and `N G` is
`Nat.card {C : Face X // C.rank = 3 ∧ C ≤ G ∧ f₀ C = 4 ∧ facetMult X C ≠ 3}`, the number of
nontriangular squares of the facet `G`.

* (a) `CentralAt.sixteen_le_polygonDefect_of_isPrismAdjacent`: if `π, π', π''` are source pairs
  with `π ≠ π''` and `π'` is prism-adjacent to `π` and to `π''`, then `V ≥ 16`.
* (b) `CentralAt.isSourceMatching_of_polygonDefect_lt_sixteen`: if `V < 16`, the source graph
  `Γ(𝒜)` of every selection `𝒜` of source pairs is a matching.

Proof of (a): write `π' = mk F`, `π = mk G`, `π'' = mk G''`, with ridges `R ≤ F ∩ G` and
`R'' ≤ F ∩ G''` with six vertices (`isPrismAdjacent_mk_iff`); `R ≠ R''` since the neighbour across a
ridge is unique (`existsUnique_ridge_neighbour`), so `C = R ∩ R''` is a square
(`PolytopeSet.exists_square_eq_inter_of_typeA`). As `π` and `π''` are not prism-adjacent
(`not_isPrismAdjacent_of_isSourcePair`), `G ∩ G'' = C` and `C' = G ∩ -G''` is a square
(`inter_eq_square_of_not_prism`). The squares of `G` in `R` lie in the source `F ≠ G`, and `C'` lies
in the source `-G'' ≠ G`, so all are nontriangular (`eq_of_combEquiv_of_facetMult_eq_three`); `C'`
is disjoint from `C ≤ R`, so `C' ⊄ R` (two squares in a ridge with six vertices meet). Hence
`N G ≥ 5` (`five_le_natCard_nontriangular`), likewise `N G'' ≥ 5` with `G'' ∩ -G`, and at most two
square orbits are common to `π` and `π''` (`ncard_commonSquares_of_not_isPrismAdjacent`), so
`V ≥ 2 (5 + 5 - 2) = 16` (`two_mul_natCard_nontriangular_add_le`). No hypothesis supplies a count.

`G ≠ G''` follows from
`π ≠ π''`, `inter_eq_square_of_not_prism` does not ask for `G ≠ -G''`, and the nontriangular
square of `G''` outside `R''` is taken directly as `G'' ∩ -G` (the antipode of `C'`)
by applying `inter_eq_square_of_not_prism` a second time with the roles of `G` and `G''` exchanged.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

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

/-- Two squares inside a ridge with six vertices meet (restated from `SourceNontriangular.lean`). -/
private theorem inter_nonempty_of_le_six (hX : PolytopeSet X) {C C' P : Face X} (hCP : C ≤ P)
    (hC'P : C' ≤ P) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hC'4 : (extremePoints ℝ (C' : Set E)).ncard = 4)
    (hP6 : (extremePoints ℝ (P : Set E)).ncard = 6) : ((C : Set E) ∩ C').Nonempty := by
  have hsub : ∀ {K : Face X}, K ≤ P → extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (P : Set E) :=
    fun {K} hK ↦ by
      have e1 : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
        K.isFaceOf.extremePoints_eq
      have e2 : extremePoints ℝ (P : Set E) = (P : Set E) ∩ extremePoints ℝ X :=
        P.isFaceOf.extremePoints_eq
      rw [e1, e2]
      exact inter_subset_inter_left _ hK
  have hfin : (extremePoints ℝ (P : Set E)).Finite :=
    (P.isFaceOf.polytopeSet hX).extremePoints_finite
  have hu := ncard_union_add_ncard_inter (extremePoints ℝ (C : Set E))
    (extremePoints ℝ (C' : Set E)) (hfin.subset (hsub hCP)) (hfin.subset (hsub hC'P))
  have hle := ncard_le_ncard (union_subset (hsub hCP) (hsub hC'P)) hfin
  obtain ⟨x, hx, hx'⟩ : (extremePoints ℝ (C : Set E) ∩ extremePoints ℝ (C' : Set E)).Nonempty :=
    nonempty_of_ncard_ne_zero (by omega)
  exact ⟨x, extremePoints_subset hx, extremePoints_subset hx'⟩

namespace CentralAt

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Source path** (a), at one end of the path: let `R` be a ridge with six vertices of the
source `F`, `G ≠ F` the source across it, and `C ≤ R` a square lying in a source `H ≠ G` such that
neither `G ∩ H` nor `G ∩ -H` is a ridge with six vertices. Then `G` has at least five
nontriangular squares. By `inter_eq_square_of_not_prism`, `G ∩ H = C` and `C' = G ∩ -H` is a
square. The squares of `G` in `R` lie in the source `F ≠ G`, and `C'` lies in the source `-H ≠ G`
(as `C ⊆ G ∩ H` is nonempty and `H ∩ -H = ∅`), so they are nontriangular
(`eq_of_combEquiv_of_facetMult_eq_three`); `C'` is disjoint from `C ≤ R`, so `C' ⊄ R`. Then
`five_le_natCard_nontriangular` applies. -/
private theorem five_le_natCard_nontriangular_of_path (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F G H R C : Face X} (hF : F.rank = 5) (hG : G.rank = 5) (hH : H.rank = 5)
    (hFA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hGA : CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hHA : CombEquiv (H : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hGF : G ≠ F) (hHG : H ≠ G)
    (hnot : ∀ R : Face X, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard = 6 →
      (R : Set E) ≠ (G : Set E) ∩ H ∧ (R : Set E) ≠ (G : Set E) ∩ -(H : Set E))
    (hR : R.rank = 4) (hRF : R ≤ F) (hRG : R ≤ G) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCR : C ≤ R)
    (hCH : C ≤ H) :
    5 ≤ Nat.card {C : Face X // C.rank = 3 ∧ C ≤ G ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      facetMult X (C : Set E) ≠ 3} := by
  obtain ⟨hI₁, C', hC', hC'4, hI₂⟩ := inter_eq_square_of_not_prism hX hfull hc h5 h18 hG hH hGA
    hHA hHG hnot hC hC4 (hCR.trans hRG) hCH
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hHX := H.coe_ne_of_rank_eq_finrank (hH.trans hd.symm) (by omega)
  have hC'mem : ∀ x ∈ (C' : Set E), x ∈ (G : Set E) ∧ x ∈ -(H : Set E) := fun x hx ↦ by
    rwa [hI₂] at hx
  refine five_le_natCard_nontriangular hX hfull hc h5 h18 hG hGA hR hRG hR6 ?_ hC' hC'4
    (fun x hx ↦ (hC'mem x hx).1) ?_ ?_
  · -- a square of `G` in `R` lies in the source `F ≠ G`
    intro D hD hD4 hDR hq
    exact hGF (eq_of_combEquiv_of_facetMult_eq_three hX hfull hc h5 h18 hF hFA hD hD4
      (hDR.trans hRF) hq hG (hDR.trans hRG) hGA)
  · -- `C'` is disjoint from `C ≤ R`
    intro hC'R
    obtain ⟨x, hx, hx'⟩ := inter_nonempty_of_le_six hX hCR hC'R hC4 hC'4 hR6
    refine Set.disjoint_left.1 (hc.disjoint_inter_inter_neg G hHX) (?_ : x ∈ (G : Set E) ∩ H)
      (hC'mem x hx')
    rw [hI₁]
    exact hx
  · -- `C'` lies in the sources `G` and `-H ≠ G`
    intro hq
    have hHG' : negFace hc H = G := eq_of_combEquiv_of_facetMult_eq_three hX hfull hc h5 h18 hG
      hGA hC' hC'4 (fun x hx ↦ (hC'mem x hx).1) hq ((Face.rank_eq_of_coe_eq_neg rfl).trans hH)
      (fun x hx ↦ (hC'mem x hx).2) (combEquiv_neg hHA)
    obtain ⟨x, hx⟩ := C.nonempty_of_rank_eq_add_one (k := 2) hC
    have hxG : x ∈ (negFace hc H : Set E) := by rw [hHG']; exact hRG (hCR hx)
    have hempty : (H : Set E) ∩ -(H : Set E) = ∅ := hc.inter_neg_eq_empty H.isFaceOf hHX
    have hx' : x ∈ (H : Set E) ∩ -(H : Set E) := ⟨hCH hx, hxG⟩
    rw [hempty] at hx'
    exact hx'

/-- **Source path (a)**: let `π, π', π''` be source pairs with `π ≠ π''` such that `π'` is
prism-adjacent to `π` and to `π''`. Then `V ≥ 16`.

With `π' = {F, -F}`, the neighbours are `π = {G, -G}` and `π'' = {G'', -G''}` across ridges
`R ≠ R''` of `F` with six vertices (`isPrismAdjacent_mk_iff`, `existsUnique_ridge_neighbour`), and
`R ∩ R''` is a square `C` (`PolytopeSet.exists_square_eq_inter_of_typeA`). As `π` and `π''` are not
prism-adjacent (`not_isPrismAdjacent_of_isSourcePair`), each of `G` and `G''` has at least five
nontriangular squares (`five_le_natCard_nontriangular`, through the private helper above), the pairs
`π` and `π''` share at most two square orbits (`ncard_commonSquares_of_not_isPrismAdjacent`), and
`V ≥ 2 (5 + 5 - 2)` (`two_mul_natCard_nontriangular_add_le`). -/
theorem sixteen_le_polygonDefect_of_isPrismAdjacent (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {π π' π'' : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπ' : IsSourcePair π')
    (hπ'' : IsSourcePair π'') (hne : π ≠ π'') (h : IsPrismAdjacent π' π)
    (h' : IsPrismAdjacent π' π'') : 16 ≤ polygonDefect X := by
  have hnot := not_isPrismAdjacent_of_isSourcePair hX hfull hc h5 h18 hπ' h h'
  have hcs := ncard_commonSquares_of_not_isPrismAdjacent hX hfull hc h5 h18 hπ hπ'' hne hnot
  obtain ⟨F, rfl⟩ := Quotient.exists_rep π'
  obtain ⟨R, ⟨G, hG⟩, hR, hRF, hR6, hRG, hGF, rfl⟩ :=
    (isPrismAdjacent_mk_iff hX hfull hc h5 F.property _).1 h
  obtain ⟨R'', ⟨G'', hG''⟩, hR'', hR''F, hR''6, hR''G'', hG''F, rfl⟩ :=
    (isPrismAdjacent_mk_iff hX hfull hc h5 F.property _).1 h'
  have hFA := (isSourcePair_mk_iff F).1 hπ'
  have hGA := (isSourcePair_mk_iff ⟨G, hG⟩).1 hπ
  have hG''A := (isSourcePair_mk_iff ⟨G'', hG''⟩).1 hπ''
  have hGG'' : G ≠ G'' := fun e ↦ hne (congrArg (Quotient.mk _) (Subtype.ext e))
  -- the two ridges differ, since the neighbour across a ridge is unique
  have hRR'' : R ≠ R'' := by
    rintro rfl
    exact hGG'' ((existsUnique_ridge_neighbour hX hfull (by omega) (F := F.val) (R := R)
      (F.property.trans h5.symm) (by rw [h5]; omega) hRF).unique ⟨hG.trans h5.symm, hRG, hGF⟩
      ⟨hG''.trans h5.symm, hR''G'', hG''F⟩)
  -- the common square `C = R ∩ R''`
  obtain ⟨C, hC, hC4, hCRR, -⟩ :=
    hX.exists_square_eq_inter_of_typeA F.property hFA hR hR'' hRF hR''F hR6 hR''6 hRR''
  have hmemC : ∀ x ∈ (C : Set E), x ∈ (R : Set E) ∧ x ∈ (R'' : Set E) := fun x hx ↦ by
    rwa [hCRR] at hx
  -- five nontriangular squares at each end
  have hN := five_le_natCard_nontriangular_of_path hX hfull hc h5 h18 F.property hG hG'' hFA hGA
      hG''A
    hGF (Ne.symm hGG'')
    (fun R₁ hR₁ hR₁6 ↦ ⟨fun e ↦ hnot ⟨hne, ⟨G, hG⟩, ⟨G'', hG''⟩, rfl, rfl, R₁, hR₁, hR₁6, e⟩,
      fun e ↦ hnot ⟨hne, ⟨G, hG⟩, negRk hc ⟨G'', hG''⟩, rfl, mk_negRk hc _, R₁, hR₁, hR₁6, e⟩⟩)
    hR hRF hRG hR6 hC hC4 (fun x hx ↦ (hmemC x hx).1) (fun x hx ↦ hR''G'' (hmemC x hx).2)
  have hN'' := five_le_natCard_nontriangular_of_path hX hfull hc h5 h18 F.property hG'' hG hFA hG''A
    hGA hG''F hGG''
    (fun R₁ hR₁ hR₁6 ↦
      ⟨fun e ↦ hnot (IsPrismAdjacent.symm ⟨hne.symm, ⟨G'', hG''⟩, ⟨G, hG⟩, rfl, rfl, R₁, hR₁,
        hR₁6, e⟩),
      fun e ↦ hnot (IsPrismAdjacent.symm ⟨hne.symm, ⟨G'', hG''⟩, negRk hc ⟨G, hG⟩, rfl,
        mk_negRk hc _, R₁, hR₁, hR₁6, e⟩)⟩)
    hR'' hR''F hR''G'' hR''6 hC hC4 (fun x hx ↦ (hmemC x hx).2) (fun x hx ↦ hRG (hmemC x hx).1)
  -- the orbit count
  have hV := two_mul_natCard_nontriangular_add_le hX hfull hc h5 hG hG''
  rcases hcs with h0 | h2
  · rw [h0] at hV
    omega
  · rw [h2] at hV
    omega

/-- **Source path (b)**: if `V < 16`, then for every selection `𝒜` of source pairs the source
graph `Γ(𝒜)` is a matching, so `source_ledger_matching` (source ledger (f)) applies to `𝒜`.
A selected pair prism-adjacent to two different selected pairs would give `V ≥ 16` by (a). -/
theorem isSourceMatching_of_polygonDefect_lt_sixteen (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π)
    (hV : polygonDefect X < 16) : IsSourceMatching 𝒜 := by
  intro π hπ π' hπ' π'' hπ'' h h'
  by_contra hne
  exact (sixteen_le_polygonDefect_of_isPrismAdjacent hX hfull hc h5 h18 (h𝒜 π' hπ') (h𝒜 π hπ)
    (h𝒜 π'' hπ'') hne h h').not_gt hV

end CentralAt

end KalaiD5
