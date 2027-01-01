/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SparsePolarLabelling

/-!
# The facet lists of a sparse four-polytope

Let `X` be a polytope of dimension `4` with seven vertices and eighteen edges whose facets are
tetrahedra or triangular bipyramids (condition (TZ)), `ζ ∈ {2, 3}` of them bipyramids (kind Z).
`exists_sparseFacets_labelling`: the vertices can be labelled `σ = (a, p, q, b, c₁, c₂, c₃)`,
written `0, …, 6`, so that the vertex sets of the facets are exactly the images of the members of
one of the three facet lists `sparseFacets k` (`LabelledFacetPairs.lean`, cases I, II, III).

Route. Start from `exists_sparseFacets_labelling_pq`: the listed sets through `p = 1` or
`q = 2` are exactly the vertex sets of the facets through `p` or `q`, and every bipyramid has a
listed vertex set. Read a facet `G` through its label set `ℓ(G) = {i | σ i ∈ G}`; a facet is
determined by it (`PolytopeSet.eq_of_extremePoints_eq`).
* A facet avoiding `p` and `q` is not a bipyramid, since the listed five-element sets all contain
  `1` or `2`. So it is a tetrahedron, and its labels are one of the five four-element subsets of
  `{a, b} ∪ C`.
* It does not contain the equator of a bipyramid `R`, that is the three vertices of `R` off its
  nonedge apex pair: otherwise the face `R ∩ G` would be `R` by (a)(iv)
  (`eq_of_le_of_forall_mem_of_bipyramid`).
* The count (a)(vi), `f₃ + ζ = 11` (`natCard_facets_add_natCard_bipyramids_eq_eleven`), fixes the
  number of facets avoiding `p` and `q`: `1`, `2` and `1` in cases I, II and III.
* `facet_cases`, by `decide +kernel`: in each case exactly that many four-element subsets of
  `{a, b} ∪ C` avoid the equators, namely the listed `abC₃`; `abC₂, abC₃`; `abC₃`.

The count replaces the *Claim* (`abCₘ` is a facet when `qaCₘ` is one and
`m ≠ i`): the facets avoiding `p` and `q` are identified among the candidates by their number, so
the faces of a tetrahedron and the diamond property are not needed.
-/

@[expose] public section

open Set Module

namespace KalaiD5.PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### The finite part -/

/-- The nonedge label pairs `{a, p}, {p, q}, {q, b}`. -/
private abbrev pathNonEdges : Finset (Finset (Fin 7)) := {{0, 1}, {1, 2}, {2, 3}}

/-- The four-element label sets avoiding `p = 1` and `q = 2`: the subsets of `{a, b} ∪ C`. -/
private abbrev abSets : Finset (Finset (Fin 7)) :=
  {{0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 5, 6}, {0, 4, 5, 6}, {3, 4, 5, 6}}

/-- The members of the list `sparseFacets k` through `p = 1` or `q = 2`. -/
private abbrev pqFacets (k : Fin 3) : Finset (Finset (Fin 7)) :=
  (sparseFacets k).filter fun s ↦ 1 ∈ s ∨ 2 ∈ s

/-- **The count** on labels: let `B` be a set of four-element
label sets avoiding `p` and `q`, none containing the equator `s \ e` of a listed bipyramid `s`
through `p` or `q` with apex pair `e`. If `pqFacets k ∪ B` has `11` members when the five-element
ones are counted twice, then it is the list `sparseFacets k`. -/
private theorem facet_cases : ∀ k : Fin 3, ∀ B ∈ abSets.powerset,
    (∀ s ∈ pqFacets k, s.card = 5 → ∀ e ∈ pathNonEdges, e ⊆ s → ∀ t ∈ B, ¬ s \ e ⊆ t) →
    (pqFacets k ∪ B).card + ((pqFacets k ∪ B).filter (·.card = 5)).card = 11 →
    pqFacets k ∪ B = sparseFacets k := by
  decide +kernel

private theorem mem_abSets : ∀ t : Finset (Fin 7), t.card = 4 → ¬ (1 ∈ t ∨ 2 ∈ t) →
    t ∈ abSets := by
  decide +kernel

/-- The listed five-element sets contain `p = 1` or `q = 2`. -/
private theorem one_mem_or_two_mem_of_card_eq_five : ∀ k : Fin 3, ∀ s ∈ sparseFacets k,
    s.card = 5 → 1 ∈ s ∨ 2 ∈ s := by
  decide +kernel

private theorem exists_eq_pair : ∀ e ∈ pathNonEdges, ∃ i j : Fin 7, i ≠ j ∧ e = {i, j} := by
  decide +kernel

/-! ### Labelled facets -/

open Classical in
/-- The labels of the points `σ i` lying in `G`. -/
private noncomputable def labelSet (σ : Fin 7 → E) (G : Set E) : Finset (Fin 7) :=
  Finset.univ.filter fun i ↦ σ i ∈ G

omit [AddCommGroup E] [Module ℝ E] in
private theorem mem_labelSet {σ : Fin 7 → E} {G : Set E} {i : Fin 7} :
    i ∈ labelSet σ G ↔ σ i ∈ G := by
  simp [labelSet]

omit [AddCommGroup E] [Module ℝ E] in
private theorem ncard_image_coe {σ : Fin 7 → E} (hinj : Function.Injective σ)
    (s : Finset (Fin 7)) : (σ '' ↑s).ncard = s.card := by
  rw [ncard_image_of_injective _ hinj, ncard_coe_finset]

/-- The vertices of a face are the images of its labels. -/
private theorem image_labelSet {σ : Fin 7 → E} (hr : Set.range σ = extremePoints ℝ X)
    (G : Face X) : σ '' ↑(labelSet σ G) = extremePoints ℝ (G : Set E) := by
  have hV : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [hV]
  ext w
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨mem_labelSet.1 hi, hr ▸ mem_range_self i⟩
  · rintro ⟨hwG, hw⟩
    rw [← hr] at hw
    obtain ⟨i, rfl⟩ := hw
    exact ⟨i, mem_labelSet.2 hwG, rfl⟩

/-- A face has the vertex set `σ '' s` iff its labels are `s`. -/
private theorem extremePoints_eq_image_iff {σ : Fin 7 → E} (hinj : Function.Injective σ)
    (hr : Set.range σ = extremePoints ℝ X) (G : Face X) (s : Finset (Fin 7)) :
    extremePoints ℝ (G : Set E) = σ '' ↑s ↔ labelSet σ G = s := by
  rw [← image_labelSet hr G]
  exact ⟨fun h ↦ Finset.coe_injective (image_injective.2 hinj h), fun h ↦ h ▸ rfl⟩

/-- A facet is determined by its labels (`PolytopeSet.eq_of_extremePoints_eq`). -/
private theorem eq_of_labelSet_eq (hX : PolytopeSet X) {σ : Fin 7 → E}
    (hr : Set.range σ = extremePoints ℝ X) {R G : Face X}
    (h : labelSet σ R = labelSet σ G) : R = G := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  exact SetLike.coe_injective (hRp.eq_of_extremePoints_eq hGp
    (by rw [← image_labelSet hr R, ← image_labelSet hr G, h]))

open Classical in
/-- The label sets of the facets of `X`. -/
private noncomputable def facetLabelSets (X : Set E) (σ : Fin 7 → E) : Finset (Finset (Fin 7)) :=
  Finset.univ.filter fun s ↦ ∃ G : Face X, G.rank = 4 ∧ labelSet σ G = s

private theorem mem_facetLabelSets {σ : Fin 7 → E} {s : Finset (Fin 7)} :
    s ∈ facetLabelSets X σ ↔ ∃ G : Face X, G.rank = 4 ∧ labelSet σ G = s := by
  simp [facetLabelSets]

/-- Counting facets by their labels: the facets with a property `P`, read on labels as `Q`, are as
many as the facet label sets satisfying `Q`. -/
private theorem natCard_facets_eq_card_filter (hX : PolytopeSet X) {σ : Fin 7 → E}
    (hr : Set.range σ = extremePoints ℝ X) {P : Face X → Prop} {Q : Finset (Fin 7) → Prop}
    [DecidablePred Q] (hPQ : ∀ G : Face X, G.rank = 4 → (P G ↔ Q (labelSet σ G))) :
    Nat.card {G : Face X // G.rank = 4 ∧ P G} = ((facetLabelSets X σ).filter Q).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun G ↦ ⟨labelSet σ G.val, Finset.mem_filter.2
    ⟨mem_facetLabelSets.2 ⟨G.val, G.property.1, rfl⟩,
        (hPQ G.val G.property.1).1 G.property.2⟩⟩) ⟨fun G G' h ↦ ?_, ?_⟩)
  · exact Subtype.ext (eq_of_labelSet_eq hX hr (congrArg Subtype.val h))
  · rintro ⟨s, hs⟩
    obtain ⟨hsA, hQ⟩ := Finset.mem_filter.1 hs
    obtain ⟨G, hG, rfl⟩ := mem_facetLabelSets.1 hsA
    exact ⟨⟨G, hG, (hPQ G hG).2 hQ⟩, rfl⟩

/-- Label form of the bound on common faces of two facets: a facet `G ≠ R` does not contain the
three
vertices of a bipyramid `R` off a nonedge `{σ i, σ j}` of `R`, since otherwise the face `R ∩ G`
would be `R` (`eq_of_le_of_forall_mem_of_bipyramid`). -/
private theorem not_sdiff_subset_labelSet (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    {σ : Fin 7 → E} (hinj : Function.Injective σ) (hr : Set.range σ = extremePoints ℝ X)
    {R G : Face X} (hR : R.rank = 4) (hG : G.rank = 4) (hRG : R ≠ G)
    (hR5 : (labelSet σ R).card = 5) {i j : Fin 7} (hi : i ∈ labelSet σ R)
    (hj : j ∈ labelSet σ R) (hij : i ≠ j) (hn : ¬ IsEdge X (σ i) (σ j)) :
    ¬ labelSet σ R \ {i, j} ⊆ labelSet σ G := by
  intro hsub
  have hVR := image_labelSet hr R
  have hR5' : (extremePoints ℝ (R : Set E)).ncard = 5 := by rw [← hVR, ncard_image_coe hinj, hR5]
  let K : Face X := ⟨(R : Set E) ∩ G, R.isFaceOf.inter G.isFaceOf⟩
  have hKR : K ≤ R := fun x hx ↦ hx.1
  have hcov : ∀ w ∈ extremePoints ℝ (R : Set E), w ≠ σ i → w ≠ σ j → w ∈ (K : Set E) := by
    intro w hw hwi hwj
    rw [← hVR] at hw
    obtain ⟨l, hl, rfl⟩ := hw
    have hl' : l ∈ labelSet σ R \ {i, j} := by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hl, fun h ↦ hwi (h ▸ rfl), fun h ↦ hwj (h ▸ rfl)⟩
    exact ⟨mem_labelSet.1 hl, mem_labelSet.1 (hsub hl')⟩
  have hK := eq_of_le_of_forall_mem_of_bipyramid hX h4 hTZ hR hR5' (hVR ▸ mem_image_of_mem σ hi)
    (hVR ▸ mem_image_of_mem σ hj) (hinj.ne hij) hn hKR hcov
  have hle : R ≤ G := fun x hx ↦ by
    have : x ∈ (K : Set E) := by rw [hK]; exact hx
    exact this.2
  rcases eq_or_lt_of_le hle with h' | h'
  · exact hRG h'
  · have := Face.rank_strictMono hX h'
    omega

/-! ### The facet lists -/

/-- Let `X` be a polytope of dimension `4` with seven vertices
and eighteen edges whose facets are tetrahedra or triangular bipyramids (five vertices, nine
edges), `ζ ∈ {2, 3}` of them bipyramids. Then the vertices can be labelled
`σ = (a, p, q, b, c₁, c₂, c₃)` so that the vertex sets of the facets are exactly the images of the
members of one of the three lists `sparseFacets k` of the facet table (cases I, II, III).

By `exists_sparseFacets_labelling_pq` the facets through `p` or `q` are the listed ones. The
other facets are tetrahedra on `{a, b} ∪ C` containing no equator of a bipyramid
(`not_sdiff_subset_labelSet`), and by `f₃ + ζ = 11`
(`natCard_facets_add_natCard_bipyramids_eq_eleven`) there are as many of them as the list has
members avoiding `p` and `q`; `facet_cases` concludes. -/
theorem exists_sparseFacets_labelling (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h18 : Nat.card {K : Face X // K.rank = 2} = 18)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    (hζ : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = 2 ∨
      Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = 3) :
    ∃ (σ : Fin 7 → E) (k : Fin 3), Function.Injective σ ∧ Set.range σ = extremePoints ℝ X ∧
      ∀ S : Set E, (∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = S) ↔
        ∃ s ∈ sparseFacets k, S = σ '' ↑s := by
  classical
  obtain ⟨σ, k, hinj, hr, hne, hk1, hk2⟩ := exists_sparseFacets_labelling_pq hX h4 h7 h18 hTZ hζ
  have hcard : ∀ G : Face X, (labelSet σ G).card = (extremePoints ℝ (G : Set E)).ncard :=
    fun G ↦ by rw [← image_labelSet hr G, ncard_image_coe hinj]
  -- the label sets of the facets through `p` or `q` are the listed ones
  have hApq : (facetLabelSets X σ).filter (fun s ↦ 1 ∈ s ∨ 2 ∈ s) = pqFacets k := by
    ext s
    simp only [Finset.mem_filter, mem_facetLabelSets]
    constructor
    · rintro ⟨⟨G, hG, rfl⟩, h12⟩
      have h12' : σ 1 ∈ (G : Set E) ∨ σ 2 ∈ (G : Set E) := h12.imp mem_labelSet.1 mem_labelSet.1
      obtain ⟨t, ht, hGt⟩ := hk2 G hG (h12'.elim Or.inl (Or.inr ∘ Or.inl))
      have e := (extremePoints_eq_image_iff hinj hr G t).1 hGt
      rw [e] at h12 ⊢
      exact ⟨ht, h12⟩
    · rintro ⟨hs, h12⟩
      obtain ⟨G, hG, hGs⟩ := hk1 s hs h12
      exact ⟨⟨G, hG, (extremePoints_eq_image_iff hinj hr G s).1 hGs⟩, h12⟩
  -- the label sets `B` of the facets avoiding `p` and `q`
  set B := (facetLabelSets X σ).filter (fun s ↦ ¬ (1 ∈ s ∨ 2 ∈ s)) with hB
  have hAB : facetLabelSets X σ = pqFacets k ∪ B := by
    rw [← hApq]
    exact (Finset.filter_union_filter_not_eq _ _).symm
  -- they are tetrahedra: the listed bipyramids pass through `p` or `q`
  have hBsub : B ⊆ abSets := by
    intro t ht
    obtain ⟨htA, h12⟩ := Finset.mem_filter.1 ht
    obtain ⟨G, hG, rfl⟩ := mem_facetLabelSets.1 htA
    refine mem_abSets _ ?_ h12
    rcases hTZ G hG with h | ⟨h5, -⟩
    · rw [hcard, h]
    · obtain ⟨s, hs, hGs⟩ := hk2 G hG (Or.inr (Or.inr h5))
      have e := (extremePoints_eq_image_iff hinj hr G s).1 hGs
      refine absurd ?_ h12
      rw [e]
      exact one_mem_or_two_mem_of_card_eq_five k s hs (by rw [← e, hcard, h5])
  -- they contain no equator of a bipyramid, by (a)(iv)
  have hequator : ∀ s ∈ pqFacets k, s.card = 5 → ∀ e ∈ pathNonEdges, e ⊆ s →
      ∀ t ∈ B, ¬ s \ e ⊆ t := by
    intro s hs hs5 e he hes t ht
    obtain ⟨i, j, hij, rfl⟩ := exists_eq_pair e he
    rw [← hApq] at hs
    obtain ⟨hsA, hs12⟩ := Finset.mem_filter.1 hs
    obtain ⟨R, hR, rfl⟩ := mem_facetLabelSets.1 hsA
    obtain ⟨htA, ht12⟩ := Finset.mem_filter.1 ht
    obtain ⟨G, hG, rfl⟩ := mem_facetLabelSets.1 htA
    have hRG : R ≠ G := by
      rintro rfl
      exact ht12 hs12
    exact not_sdiff_subset_labelSet hX h4 hTZ hinj hr hR hG hRG hs5
      (hes (Finset.mem_insert_self i {j})) (hes (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self j))) hij ((hne i j hij).2 he)
  -- the count `f₃ + ζ = 11`, on labels
  have h11 := natCard_facets_add_natCard_bipyramids_eq_eleven hX h4 hTZ h7 h18
  have hf : Nat.card {G : Face X // G.rank = 4} = (facetLabelSets X σ).card := by
    have := natCard_facets_eq_card_filter hX hr (σ := σ) (P := fun _ ↦ True) (Q := fun _ ↦ True)
      fun _ _ ↦ Iff.rfl
    simpa using this
  have hz : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} =
        ((facetLabelSets X σ).filter (·.card = 5)).card := by
    refine natCard_facets_eq_card_filter hX hr fun G hG ↦ ?_
    rw [hcard]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases hTZ G hG with h' | h'
    · omega
    · exact h'.2
  rw [hf, hz, hAB] at h11
  have hAL : facetLabelSets X σ = sparseFacets k :=
    hAB.trans (facet_cases k B (Finset.mem_powerset.2 hBsub) hequator h11)
  refine ⟨σ, k, hinj, hr, fun S ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨G, hG, rfl⟩
    exact ⟨labelSet σ G, hAL ▸ mem_facetLabelSets.2 ⟨G, hG, rfl⟩, (image_labelSet hr G).symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨G, hG, hGs⟩ := mem_facetLabelSets.1 (hAL ▸ hs)
    exact ⟨G, hG, by rw [← hGs, image_labelSet hr G]⟩

end KalaiD5.PolytopeSet
