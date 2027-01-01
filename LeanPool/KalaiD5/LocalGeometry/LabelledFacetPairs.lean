/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.LocalGeometry.CoverMoment

/-!
# Labelled facet pairs: the finite devices of the sparse polar moments lemma

* `omitFacetPairs X J`: the number `n_J` of ordered pairs `(R, S)` of distinct facets (faces of
  rank `4`) of `X` that together omit exactly `J`, that is `V(X) \ (R ∪ S) = J`.
* `labelledOmitPairs L J`: the same count for a list `L` of label sets in `Fin n`.
* `sparseFacets k`: the three facet lists of the facet table (cases I, II, III), with the labels
  `a, p, q, b, c₁, c₂, c₃` written `0, …, 6`.
* `PolytopeSet.omitFacetPairs_image_eq_labelledOmitPairs` and
  `PolytopeSet.coverFacetPairs_eq_labelledOmitPairs_empty`: if `σ : Fin n → E` enumerates the
  vertices of `X` injectively and `L` lists exactly the vertex label sets of the facets, the
  geometric counts are the labelled ones. The map `G ↦ {i | σ i ∈ G}` is a bijection from the
  facets onto `L` (`PolytopeSet.eq_of_extremePoints_eq`, `IsFaceOf.extremePoints_eq`); for the
  covering pairs of a four-polytope, `R ≠ S` holds since a facet misses a vertex
  (`Face.extremePoints_ssubset_of_lt`).
* `thirty_two_le_labelledOmitPairs_sparseFacets`: the case analysis of the proof of
  the sparse polar moments lemma (b) on the lists, through two finite lemmas proved by
  `decide +kernel`.

The lists and `labelledOmitPairs` are finite combinatorics: they occur only in conclusions and
in counts of explicit lists, never as hypotheses of a geometric declaration.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **The count `n_J`**: the number of ordered pairs `(R, S)` of distinct facets (faces of rank
`4`) of `X` that together omit exactly `J`, that is `V(X) \ (R ∪ S) = J`. -/
noncomputable def omitFacetPairs (X J : Set E) : ℕ :=
  Nat.card {p : Face X × Face X // p.1.rank = 4 ∧ p.2.rank = 4 ∧ p.1 ≠ p.2 ∧
    extremePoints ℝ X \ ((p.1 : Set E) ∪ p.2) = J}

/-- **The labelled count `n_J`**: the number of ordered pairs `(s, t) ∈ L × L` with `s ≠ t` and
`{0, …, n - 1} \ (s ∪ t) = J`. -/
def labelledOmitPairs {n : ℕ} (L : Finset (Finset (Fin n))) (J : Finset (Fin n)) : ℕ :=
  ((L ×ˢ L).filter fun st ↦ st.1 ≠ st.2 ∧ Finset.univ \ (st.1 ∪ st.2) = J).card

/-- **The facet lists of the sparse polar structure lemma (d)**, with the labels
`a = 0, p = 1, q = 2, b = 3, c₁ = 4, c₂ = 5, c₃ = 6`: `sparseFacets 0` is case I (`ζ = 2`,
`ε = 0`), `sparseFacets 1` is case II (`ζ = 2`, `ε = 1`) and `sparseFacets 2` is case III
(`ζ = 3`). Each member is the vertex label set of a facet of the facet table. -/
def sparseFacets : Fin 3 → Finset (Finset (Fin 7)) := ![
  {{1,4,5,6}, {2,4,5,6}, {0,1,3,5,6}, {0,2,3,4,6}, {1,3,4,6}, {1,3,4,5}, {0,2,5,6}, {0,2,4,5},
   {0,3,4,5}},
  {{1,2,4,5,6}, {0,1,3,5,6}, {1,3,4,6}, {1,3,4,5}, {0,2,5,6}, {0,2,4,6}, {0,2,4,5}, {0,3,4,6},
   {0,3,4,5}},
  {{1,2,4,5,6}, {0,1,3,5,6}, {0,2,3,4,6}, {1,3,4,6}, {1,3,4,5}, {0,2,5,6}, {0,2,4,5},
   {0,3,4,5}}]

-- consistency checks of the lists: `9`, `9` and `8` facets, `ζ` of them
-- with five vertices, and `2 N = 16, 18, 18`
example : ((sparseFacets 0).filter (·.card = 5)).card = 2 ∧ (sparseFacets 0).card = 9 ∧
    ((sparseFacets 1).filter (·.card = 5)).card = 2 ∧ (sparseFacets 1).card = 9 ∧
    ((sparseFacets 2).filter (·.card = 5)).card = 3 ∧ (sparseFacets 2).card = 8 := by
  decide +kernel
example : labelledOmitPairs (sparseFacets 0) ∅ = 16 ∧ labelledOmitPairs (sparseFacets 1) ∅ = 18 ∧
    labelledOmitPairs (sparseFacets 2) ∅ = 18 := by
  decide +kernel

namespace PolytopeSet

/-! ### The bridges -/

variable {n : ℕ} {σ : Fin n → E} {L : Finset (Finset (Fin n))}

open Classical in
/-- The labels of the points `σ i` lying in `G`. -/
private noncomputable def labels (σ : Fin n → E) (G : Set E) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ σ i ∈ G

omit [AddCommGroup E] [Module ℝ E] in
private theorem mem_labels {G : Set E} {i : Fin n} : i ∈ labels σ G ↔ σ i ∈ G := by
  simp [labels]

omit [AddCommGroup E] [Module ℝ E] in
private theorem image_injective (hσ : Function.Injective σ) :
    Function.Injective fun s : Finset (Fin n) ↦ σ '' (s : Set (Fin n)) :=
  (Set.image_injective.2 hσ).comp Finset.coe_injective

/-- The vertices of a face `G` are the images of its labels. -/
private theorem image_labels (hr : Set.range σ = extremePoints ℝ X) (G : Face X) :
    σ '' (labels σ (G : Set E) : Set (Fin n)) = extremePoints ℝ (G : Set E) := by
  rw [show extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X from
    G.isFaceOf.extremePoints_eq, ← hr]
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨mem_labels.1 hi, i, rfl⟩
  · rintro ⟨hx, i, rfl⟩
    exact ⟨i, mem_labels.2 hx, rfl⟩

/-- The vertices omitted by `G ∪ G'` are the images of the labels omitted by their labels. -/
private theorem diff_eq_image (hr : Set.range σ = extremePoints ℝ X) (G G' : Set E) :
    extremePoints ℝ X \ (G ∪ G') =
      σ '' (Finset.univ \ (labels σ G ∪ labels σ G') : Finset (Fin n)) := by
  rw [← hr]
  ext x
  simp only [mem_sdiff, mem_range, mem_union, mem_image, Finset.coe_sdiff, Finset.coe_univ,
    Finset.coe_union, Finset.mem_coe, mem_labels, not_or]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨i, ⟨trivial, h⟩, rfl⟩
  · rintro ⟨i, ⟨-, h⟩, rfl⟩
    exact ⟨⟨i, rfl⟩, h⟩

/-- Faces with the same labels are equal. -/
private theorem labels_injective (hX : PolytopeSet X) (hr : Set.range σ = extremePoints ℝ X)
    {G G' : Face X} (h : labels σ (G : Set E) = labels σ (G' : Set E)) : G = G' :=
  SetLike.coe_injective <| (G.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq
    (G'.isFaceOf.polytopeSet hX) ((image_labels hr G).symm.trans (h ▸ image_labels hr G'))

/-- The labels of a facet are a member of `L`. -/
private theorem labels_mem (hσ : Function.Injective σ) (hr : Set.range σ = extremePoints ℝ X)
    (hL : ∀ S : Set E, (∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = S) ↔
      ∃ s ∈ L, S = σ '' ↑s)
    {G : Face X} (hG : G.rank = 4) : labels σ (G : Set E) ∈ L := by
  obtain ⟨s, hs, h⟩ := (hL _).1 ⟨G, hG, rfl⟩
  rwa [image_injective hσ ((image_labels hr G).trans h)]

/-- Every member of `L` is the label set of a facet. -/
private theorem exists_labels_eq (hσ : Function.Injective σ)
    (hr : Set.range σ = extremePoints ℝ X)
    (hL : ∀ S : Set E, (∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = S) ↔
      ∃ s ∈ L, S = σ '' ↑s)
    {s : Finset (Fin n)} (hs : s ∈ L) :
    ∃ G : Face X, G.rank = 4 ∧ labels σ (G : Set E) = s := by
  obtain ⟨G, hG, h⟩ := (hL _).2 ⟨s, hs, rfl⟩
  exact ⟨G, hG, image_injective hσ ((image_labels hr G).trans h)⟩

/-- **The bridge for `n_J`**: if `σ` enumerates the vertices of `X` injectively and `L`
lists exactly the vertex label sets of the facets, the number of ordered pairs of distinct facets
omitting exactly `σ(J)` is the labelled count `labelledOmitPairs L J`. -/
theorem omitFacetPairs_image_eq_labelledOmitPairs (hX : PolytopeSet X) {σ : Fin n → E}
    (hσ : Function.Injective σ) (hr : Set.range σ = extremePoints ℝ X)
    {L : Finset (Finset (Fin n))}
    (hL : ∀ S : Set E, (∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = S) ↔
      ∃ s ∈ L, S = σ '' ↑s)
    (J : Finset (Fin n)) :
    omitFacetPairs X (σ '' ↑J) = labelledOmitPairs L J := by
  classical
  rw [omitFacetPairs, labelledOmitPairs, ← Nat.card_eq_finsetCard]
  have hf : ∀ p : {p : Face X × Face X // p.1.rank = 4 ∧ p.2.rank = 4 ∧ p.1 ≠ p.2 ∧
      extremePoints ℝ X \ ((p.1 : Set E) ∪ p.2) = σ '' ↑J},
      (labels σ (p.val.1 : Set E), labels σ (p.val.2 : Set E)) ∈
        (L ×ˢ L).filter fun st ↦ st.1 ≠ st.2 ∧ Finset.univ \ (st.1 ∪ st.2) = J := by
    rintro ⟨p, h1, h2, hne, hJ⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨labels_mem hσ hr hL h1, labels_mem hσ hr hL h2⟩, fun h ↦ hne (labels_injective hX hr h),
      image_injective hσ ?_⟩
    exact (diff_eq_image hr _ _).symm.trans hJ
  refine Nat.card_congr (Equiv.ofBijective (fun p ↦ ⟨_, hf p⟩) ⟨?_, ?_⟩)
  · intro p q h
    have h' := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at h'
    exact Subtype.ext (Prod.ext (labels_injective hX hr h'.1) (labels_injective hX hr h'.2))
  · rintro ⟨⟨s, t⟩, hst⟩
    obtain ⟨hst, hne, hJ⟩ := Finset.mem_filter.1 hst
    obtain ⟨hs, ht⟩ := Finset.mem_product.1 hst
    obtain ⟨G, hG, hGs⟩ := exists_labels_eq hσ hr hL hs
    obtain ⟨G', hG', hGt⟩ := exists_labels_eq hσ hr hL ht
    refine ⟨⟨(G, G'), hG, hG', fun h ↦ hne ?_, ?_⟩, Subtype.ext (Prod.ext hGs hGt)⟩
    · have h' : G = G' := h
      rw [← hGs, ← hGt, h']
    · change _ \ ((G : Set E) ∪ G') = _
      rw [diff_eq_image hr, hGs, hGt, ← hJ]

/-- A facet of a four-polytope misses a vertex. -/
private theorem exists_mem_extremePoints_notMem (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {G : Face X} (hG : G.rank = 4) :
    ∃ w ∈ extremePoints ℝ X, w ∉ (G : Set E) := by
  let T : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hGT : G < T := by
    refine lt_of_le_of_ne G.isFaceOf.isExtreme.subset fun h ↦ ?_
    have hGX : (G : Set E) = X := congrArg (fun F : Face X ↦ (F : Set E)) h
    have hr4 :=
      Face.rank_eq_finrank_vectorSpan_add_one G (G.nonempty_of_rank_eq_add_one (k := 3) hG)
    rw [hGX, h4] at hr4
    omega
  obtain ⟨w, hwT, hwG⟩ := Set.exists_of_ssubset (Face.extremePoints_ssubset_of_lt hX hGT)
  exact ⟨w, hwT, fun hw ↦ hwG (G.isFaceOf.extremePoints_eq.ge ⟨hw, hwT⟩)⟩

/-- **The bridge for `2 N`**: for a four-polytope `X`, if `σ` enumerates its vertices
injectively and `L` lists exactly the vertex label sets of its facets, the ordered covering
pairs of facets are counted by `labelledOmitPairs L ∅`. Distinctness is automatic, as a facet
misses a vertex. -/
theorem coverFacetPairs_eq_labelledOmitPairs_empty (hX : PolytopeSet X) {σ : Fin n → E}
    (hσ : Function.Injective σ) (hr : Set.range σ = extremePoints ℝ X)
    {L : Finset (Finset (Fin n))}
    (hL : ∀ S : Set E, (∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = S) ↔
      ∃ s ∈ L, S = σ '' ↑s)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) : coverFacetPairs X = labelledOmitPairs L ∅ := by
  rw [← omitFacetPairs_image_eq_labelledOmitPairs hX hσ hr hL, Finset.coe_empty, Set.image_empty,
    coverFacetPairs, omitFacetPairs]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
  rw [Set.sdiff_eq_empty]
  constructor
  · rintro ⟨h1, h2, hcov⟩
    refine ⟨h1, h2, fun heq ↦ ?_, fun w hw ↦ hcov w hw⟩
    obtain ⟨w, hw, hwG⟩ := exists_mem_extremePoints_notMem hX h4 h1
    rcases hcov w hw with h | h
    · exact hwG h
    · exact hwG (heq ▸ h)
  · rintro ⟨h1, h2, -, hcov⟩
    exact ⟨h1, h2, fun w hw ↦ hcov hw⟩

end PolytopeSet

/-! ### The finite lemma -/

/-- Two labels that may share an edge of the dependency polygon: only `c₂, c₃` in case II. -/
private theorem compat_cases : ∀ k : Fin 3, ∀ v v' : Fin 7, v ≠ v' →
    (∀ s ∈ sparseFacets k, v ∈ s ∨ v' ∈ s) →
    (∀ u, (Finset.univ \ {v, u} ∈ sparseFacets k ↔ Finset.univ \ {v', u} ∈ sparseFacets k)) →
    k = 1 ∧ (v = 5 ∨ v = 6) ∧ (v' = 5 ∨ v' = 6) := by
  decide +kernel

/-- The closure bound, for every candidate union `A` of the members. -/
private theorem closure_bound : ∀ k : Fin 3, ∀ A : Finset (Fin 7),
    (∀ v ∈ A, ∃ s ∈ sparseFacets k, v ∉ s ∧ Finset.univ \ s ⊆ A) →
    (3 ≤ A.card → 32 ≤ labelledOmitPairs (sparseFacets k) ∅ +
      ∑ v ∈ A, labelledOmitPairs (sparseFacets k) {v}) ∧
    (k = 1 → {5, 6} ⊆ A → 2 ≤ (A \ {5, 6}).card → 32 ≤ labelledOmitPairs (sparseFacets k) ∅ +
      ∑ v ∈ A \ {5, 6}, labelledOmitPairs (sparseFacets k) {v}) := by
  decide +kernel

/-- **The finite lemma** (the case analysis of the sparse polar moments lemma (b) on the
lists): for a family `𝓙` of at least three nonempty pairwise disjoint label sets satisfying, on
labels, conditions (i)-(iii) of the polar type weights lemma (b) (`hb`: two labels of one member
lie in no common omitted set of a facet and have the same partners in the omitted pairs; `hc`:
every label of a member is omitted by a facet whose omitted labels all lie in members),
`2 N + ∑_{J ∈ 𝓙} n_J ≥ 32`. -/
theorem thirty_two_le_labelledOmitPairs_sparseFacets (k : Fin 3) (𝓙 : Finset (Finset (Fin 7)))
    (h3 : 3 ≤ 𝓙.card) (hne : ∀ J ∈ 𝓙, J.Nonempty)
    (hdisj : ∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, J ≠ J' → Disjoint J J')
    (hb : ∀ J ∈ 𝓙, ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' → (∀ s ∈ sparseFacets k, v ∈ s ∨ v' ∈ s) ∧
      ∀ u, (Finset.univ \ {v, u} ∈ sparseFacets k ↔ Finset.univ \ {v', u} ∈ sparseFacets k))
    (hc : ∀ J ∈ 𝓙, ∀ v ∈ J, ∃ s ∈ sparseFacets k, v ∉ s ∧ ∀ u ∉ s, ∃ J' ∈ 𝓙, u ∈ J') :
    32 ≤ labelledOmitPairs (sparseFacets k) ∅ +
      ∑ J ∈ 𝓙, labelledOmitPairs (sparseFacets k) J := by
  classical
  set A := 𝓙.biUnion id with hA
  have hclosed : ∀ v ∈ A, ∃ s ∈ sparseFacets k, v ∉ s ∧ Finset.univ \ s ⊆ A := by
    intro v hv
    obtain ⟨J, hJ, hvJ⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨s, hs, hvs, hu⟩ := hc J hJ v hvJ
    refine ⟨s, hs, hvs, fun u hu' ↦ ?_⟩
    obtain ⟨J', hJ', huJ'⟩ := hu u (Finset.mem_sdiff.1 hu').2
    exact Finset.mem_biUnion.2 ⟨J', hJ', huJ'⟩
  -- a member with two elements is `{5, 6}`, in case II
  have hmem : ∀ J ∈ 𝓙, J.card = 1 ∨ (k = 1 ∧ J = {5, 6}) := by
    intro J hJ
    rcases Nat.lt_or_ge J.card 2 with h | h
    · left; have := (hne J hJ).card_pos; omega
    · right
      obtain ⟨v, hv, v', hv', hvv'⟩ := Finset.one_lt_card.1 h
      have hc' := fun w (hw : w ∈ J) (w' : Fin 7) (hw' : w' ∈ J) (hww' : w ≠ w') ↦
        compat_cases k w w' hww' (hb J hJ w hw w' hw' hww').1 (hb J hJ w hw w' hw' hww').2
      obtain ⟨hk, hv56, hv'56⟩ := hc' v hv v' hv' hvv'
      refine ⟨hk, Finset.Subset.antisymm (fun w hw ↦ ?_) ?_⟩
      · by_cases hwv : w = v
        · subst hwv; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv56
        · obtain ⟨-, h1, -⟩ := hc' w hw v hv hwv
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact h1
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hv56 with rfl | rfl <;> rcases hv'56 with rfl | rfl <;> rcases hw with rfl | rfl <;>
          first | exact hv | exact hv' | exact absurd rfl hvv'
  -- the singleton members
  set 𝓙₁ := 𝓙.filter (·.card = 1) with h𝓙₁
  have hpd : ∀ 𝓚 ⊆ 𝓙, (𝓚 : Set (Finset (Fin 7))).PairwiseDisjoint id :=
    fun 𝓚 h𝓚 J hJ J' hJ' h ↦ hdisj J (h𝓚 hJ) J' (h𝓚 hJ') h
  have hsum₁ : ∑ J ∈ 𝓙₁, labelledOmitPairs (sparseFacets k) J =
      ∑ v ∈ 𝓙₁.biUnion id, labelledOmitPairs (sparseFacets k) {v} := by
    rw [Finset.sum_biUnion (hpd _ (Finset.filter_subset _ _))]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hJ).2
    simp
  have hcard₁ : (𝓙₁.biUnion id).card = 𝓙₁.card := by
    rw [Finset.card_biUnion (hpd _ (Finset.filter_subset _ _)), Finset.card_eq_sum_ones 𝓙₁]
    exact Finset.sum_congr rfl fun J hJ ↦ (Finset.mem_filter.1 hJ).2
  have hle : ∑ J ∈ 𝓙₁, labelledOmitPairs (sparseFacets k) J ≤
      ∑ J ∈ 𝓙, labelledOmitPairs (sparseFacets k) J :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  by_cases h56 : k = 1 ∧ ({5, 6} : Finset (Fin 7)) ∈ 𝓙
  · obtain ⟨hk, h56⟩ := h56
    have h𝓙 : 𝓙 = insert {5, 6} 𝓙₁ := by
      ext J
      simp only [Finset.mem_insert, h𝓙₁, Finset.mem_filter]
      constructor
      · intro hJ
        rcases hmem J hJ with h | ⟨-, rfl⟩
        · exact Or.inr ⟨hJ, h⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hJ, -⟩) <;> assumption
    have hnot : ({5, 6} : Finset (Fin 7)) ∉ 𝓙₁ := by
      simp [h𝓙₁]
    have hcardJ : 𝓙.card = 𝓙₁.card + 1 := by rw [h𝓙, Finset.card_insert_of_notMem hnot]
    have hS : 𝓙₁.biUnion id = A \ {5, 6} := by
      rw [hA, h𝓙, Finset.biUnion_insert]
      ext v
      simp only [id, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hv
        refine ⟨Or.inr hv, fun h5 ↦ ?_⟩
        obtain ⟨J, hJ, hvJ⟩ := Finset.mem_biUnion.1 hv
        have hJ𝓙 : J ∈ 𝓙 := (Finset.mem_filter.1 hJ).1
        have hJne : J ≠ {5, 6} := fun h ↦ hnot (h ▸ hJ)
        exact Finset.disjoint_left.1 (hdisj J hJ𝓙 {5, 6} h56 hJne) hvJ h5
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
    have hsub : ({5, 6} : Finset (Fin 7)) ⊆ A := fun v hv ↦ Finset.mem_biUnion.2 ⟨_, h56, hv⟩
    have := (closure_bound k A hclosed).2 hk hsub (by rw [← hS, hcard₁]; omega)
    rw [← hS, ← hsum₁] at this
    omega
  · have h𝓙 : 𝓙₁ = 𝓙 := by
      refine Finset.filter_true_of_mem fun J hJ ↦ ?_
      rcases hmem J hJ with h | ⟨hk, rfl⟩
      · exact h
      · exact absurd ⟨hk, hJ⟩ h56
    have hS : 𝓙₁.biUnion id = A := by rw [h𝓙]
    have := (closure_bound k A hclosed).1 (by rw [← hS, hcard₁, h𝓙]; exact h3)
    rw [← hS, ← hsum₁] at this
    omega

end KalaiD5
