/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.LabelledFacetPairs

/-!
# The four-square-pyramid facet table and its finite bound

* `fourSquarePyramidFacets`: the vertex label sets of the facets of the four-square-pyramid
  configuration, with the labels
  `A, x₀, x₁, B, y₀, y₁, w` written `0, …, 6`.
* `card_eq_one_or_mem_of_blocks` and `le_labelledOmitPairs_add_sum_of_blocks`: bookkeeping for
  families of members that are singletons or two-element blocks.
* `twenty_eight_le_labelledOmitPairs_fourSquarePyramidFacets`: the proof of the strict bound on
  the list, through finite lemmas proved by `decide +kernel`, as for
  `twenty_eight_le_labelledOmitPairs_pairedSquareFacets`.

The list is finite combinatorics: it occurs only in conclusions and in counts of explicit lists,
never as a hypothesis of a geometric declaration.
-/

@[expose] public section

namespace KalaiD5

/-- **The facet table of the four-square-pyramid proposition (b)**, with the labels `A, x₀, x₁, B,
y₀, y₁, w` written
`0, …, 6`: the square pyramids `By₀y₁w·x₀`, `By₀y₁w·x₁`, `Ax₀x₁w·y₀`, `Ax₀x₁w·y₁` and the
tetrahedra `ABxᵢyⱼ`. -/
def fourSquarePyramidFacets : Finset (Finset (Fin 7)) :=
  {{1, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, {0, 1, 2, 4, 6}, {0, 1, 2, 5, 6},
   {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 2, 3, 4}, {0, 2, 3, 5}}

/-! ### Consistency checks of the list -/

/-- Eight facets, four with five vertices and four with four. -/
private theorem card_fourSquarePyramidFacets : fourSquarePyramidFacets.card = 8 ∧
    (fourSquarePyramidFacets.filter (·.card = 5)).card = 4 ∧
    (fourSquarePyramidFacets.filter (·.card = 4)).card = 4 := by
  decide +kernel

/-- The omitted sets of the facets. -/
private theorem image_compl_fourSquarePyramidFacets :
    fourSquarePyramidFacets.image (Finset.univ \ ·) =
      {{0, 2}, {0, 1}, {3, 5}, {3, 4}, {2, 5, 6}, {2, 4, 6}, {1, 5, 6}, {1, 4, 6}} := by
  decide +kernel

/-- The facet numbers `k_v` at `A, x₀, x₁, B, y₀, y₁, w`. -/
private theorem facetNumbers_fourSquarePyramidFacets :
    (List.finRange 7).map (fun v ↦ (fourSquarePyramidFacets.filter (v ∈ ·)).card) =
      [6, 5, 5, 6, 5, 5, 4] := by
  decide +kernel

/-- `n_{x₀x₁} = n_{y₀y₁} = 0`. -/
private theorem labelledOmitPairs_fourSquarePyramidFacets_blocks :
    labelledOmitPairs fourSquarePyramidFacets {1, 2} = 0 ∧
      labelledOmitPairs fourSquarePyramidFacets {4, 5} = 0 := by
  decide +kernel

/-! ### Bookkeeping for singleton and block members -/

/-- A nonempty `J` whose distinct elements always lie in a common block of a family `𝓑` of
pairwise disjoint two-element blocks is a singleton or a block. -/
theorem card_eq_one_or_mem_of_blocks {n : ℕ} (𝓑 : Finset (Finset (Fin n)))
    (h2 : ∀ B ∈ 𝓑, B.card = 2) (hd : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B')
    {J : Finset (Fin n)} (hJ : J.Nonempty)
    (hc : ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' → ∃ B ∈ 𝓑, v ∈ B ∧ v' ∈ B) :
    J.card = 1 ∨ J ∈ 𝓑 := by
  classical
  rcases Nat.lt_or_ge J.card 2 with h | h
  · left; have := hJ.card_pos; omega
  · right
    obtain ⟨v, hv, v', hv', hvv'⟩ := Finset.one_lt_card.1 h
    obtain ⟨B, hB, hvB, hv'B⟩ := hc v hv v' hv' hvv'
    have hpair : ({v, v'} : Finset (Fin n)) ⊆ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hBeq : B = {v, v'} :=
      (Finset.eq_of_subset_of_card_le hpair (by rw [h2 B hB, Finset.card_pair hvv'])).symm
    have hJB : J ⊆ B := by
      intro w hw
      by_cases hwv : w = v
      · rw [hwv]; exact hvB
      · obtain ⟨B', hB', hwB', hvB'⟩ := hc w hw v hv hwv
        by_cases hBB' : B = B'
        · rw [hBB']; exact hwB'
        · exact absurd hvB' (Finset.disjoint_left.1 (hd B hB B' hB' hBB') hvB)
    have hBJ : B ⊆ J := by
      rw [hBeq]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.Subset.antisymm hJB hBJ]
    exact hB

/-- **Reduction to the singleton members.** Let `𝓙` be a family of at least `k` pairwise disjoint
members, each a singleton or a block of `𝓑` (blocks have at least two elements). If, for every
set `T` of block members, the bound `m ≤ 2N + ∑ n_{v}` over the labels `v` of the singleton
members (the union of all members minus the union of `T`) holds whenever the members number at
least `k`, then `m ≤ 2N + ∑_{J ∈ 𝓙} n_J`. -/
theorem le_labelledOmitPairs_add_sum_of_blocks {n : ℕ} (L 𝓑 𝓙 : Finset (Finset (Fin n)))
    (k m : ℕ) (h𝓑 : ∀ B ∈ 𝓑, 2 ≤ B.card) (hk : k ≤ 𝓙.card)
    (hdisj : ∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, J ≠ J' → Disjoint J J')
    (hmem : ∀ J ∈ 𝓙, J.card = 1 ∨ J ∈ 𝓑)
    (hbound : ∀ T ⊆ 𝓑, T ⊆ 𝓙 → k ≤ (𝓙.biUnion id \ T.biUnion id).card + T.card →
      m ≤ labelledOmitPairs L ∅ +
        ∑ v ∈ 𝓙.biUnion id \ T.biUnion id, labelledOmitPairs L {v}) :
    m ≤ labelledOmitPairs L ∅ + ∑ J ∈ 𝓙, labelledOmitPairs L J := by
  classical
  set T := 𝓙.filter (· ∈ 𝓑) with hT
  set 𝓙₁ := 𝓙.filter (·.card = 1) with h𝓙₁
  have hpd : (𝓙₁ : Set (Finset (Fin n))).PairwiseDisjoint id :=
    fun J hJ J' hJ' h ↦ hdisj J (Finset.mem_filter.1 hJ).1 J' (Finset.mem_filter.1 hJ').1 h
  have hsplit : ∀ J ∈ 𝓙, J ∈ 𝓑 ↔ ¬ J.card = 1 := fun J hJ ↦ by
    constructor
    · intro hB h1; have := h𝓑 J hB; omega
    · intro h1; exact (hmem J hJ).resolve_left h1
  have hcard : 𝓙₁.card + T.card = 𝓙.card := by
    have hT' : T = 𝓙.filter (fun J ↦ ¬ J.card = 1) :=
      Finset.filter_congr fun J hJ ↦ hsplit J hJ
    rw [hT', h𝓙₁]
    exact Finset.card_filter_add_card_filter_not _
  have hunion : 𝓙₁.biUnion id = 𝓙.biUnion id \ T.biUnion id := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, id, h𝓙₁, hT, Finset.mem_filter,
      not_exists, not_and]
    constructor
    · rintro ⟨J, ⟨hJ, h1⟩, hv⟩
      refine ⟨⟨J, hJ, hv⟩, fun J' ⟨hJ', hB⟩ hv' ↦ ?_⟩
      have hne' : J ≠ J' := fun h ↦ by subst h; have := h𝓑 J hB; omega
      exact Finset.disjoint_left.1 (hdisj J hJ J' hJ' hne') hv hv'
    · rintro ⟨⟨J, hJ, hv⟩, hnot⟩
      refine ⟨J, ⟨hJ, ?_⟩, hv⟩
      by_contra h1
      exact hnot J ⟨hJ, (hsplit J hJ).2 h1⟩ hv
  have hsum₁ : ∑ J ∈ 𝓙₁, labelledOmitPairs L J =
      ∑ v ∈ 𝓙₁.biUnion id, labelledOmitPairs L {v} := by
    rw [Finset.sum_biUnion hpd]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hJ).2
    simp
  have hcard₁ : (𝓙₁.biUnion id).card = 𝓙₁.card := by
    rw [Finset.card_biUnion hpd, Finset.card_eq_sum_ones 𝓙₁]
    exact Finset.sum_congr rfl fun J hJ ↦ (Finset.mem_filter.1 hJ).2
  have hle : ∑ J ∈ 𝓙₁, labelledOmitPairs L J ≤ ∑ J ∈ 𝓙, labelledOmitPairs L J :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have := hbound T (fun J hJ ↦ (Finset.mem_filter.1 hJ).2) (Finset.filter_subset _ _)
    (by rw [← hunion, hcard₁]; omega)
  rw [← hunion, ← hsum₁] at this
  omega

/-! ### The four-square-pyramid strict theorem on the list -/

/-- Two labels that may share a member: `x₀, x₁` or `y₀, y₁`. -/
private theorem compat_fourSquarePyramid : ∀ v v' : Fin 7, v ≠ v' →
    (∀ s ∈ fourSquarePyramidFacets, v ∈ s ∨ v' ∈ s) →
    (∀ u, u ≠ v → u ≠ v' → (Finset.univ \ {v, u} ∈ fourSquarePyramidFacets ↔
      Finset.univ \ {v', u} ∈ fourSquarePyramidFacets)) →
    ∃ B ∈ ({{1, 2}, {4, 5}} : Finset (Finset (Fin 7))), v ∈ B ∧ v' ∈ B := by
  decide +kernel

/-- The cover count `2N = 24` and the singleton counts `n_v` on the list:
`n_A = n_B = 2`, `n_w = n_{xᵢ} = n_{yⱼ} = 4`. -/
private theorem labelledOmitPairs_fourSquarePyramidFacets :
    labelledOmitPairs fourSquarePyramidFacets ∅ = 24 ∧ ∀ v : Fin 7,
      labelledOmitPairs fourSquarePyramidFacets {v} = (![2, 4, 4, 2, 4, 4, 4] : Fin 7 → ℕ) v := by
  decide +kernel

/-- The closure bound, for every candidate union `A` of the members, in the four cases for the
block members (none, `{x₀, x₁}`, `{y₀, y₁}`, both): the singleton members contribute at least
`4`. -/
private theorem closure_fourSquarePyramid : ∀ A : Finset (Fin 7),
    (∀ v ∈ A, ∃ s ∈ fourSquarePyramidFacets, v ∉ s ∧ Finset.univ \ s ⊆ A) →
    (3 ≤ A.card → 4 ≤ ∑ v ∈ A, (![2, 4, 4, 2, 4, 4, 4] : Fin 7 → ℕ) v) ∧
    ({1, 2} ⊆ A → 2 ≤ (A \ {1, 2}).card →
      4 ≤ ∑ v ∈ A \ {1, 2}, (![2, 4, 4, 2, 4, 4, 4] : Fin 7 → ℕ) v) ∧
    ({4, 5} ⊆ A → 2 ≤ (A \ {4, 5}).card →
      4 ≤ ∑ v ∈ A \ {4, 5}, (![2, 4, 4, 2, 4, 4, 4] : Fin 7 → ℕ) v) ∧
    ({1, 2, 4, 5} ⊆ A → 1 ≤ (A \ {1, 2, 4, 5}).card →
      4 ≤ ∑ v ∈ A \ {1, 2, 4, 5}, (![2, 4, 4, 2, 4, 4, 4] : Fin 7 → ℕ) v) := by
  decide +kernel

/-- The subsets of a family of two blocks. -/
private theorem subset_pair_cases {α : Type*} [DecidableEq α] {B₁ B₂ : α} {T : Finset α}
    (h : T ⊆ {B₁, B₂}) : T = ∅ ∨ T = {B₁} ∨ T = {B₂} ∨ T = {B₁, B₂} := by
  rw [Finset.subset_insert_iff, Finset.subset_singleton_iff] at h
  by_cases h1 : B₁ ∈ T
  · rcases h with h | h
    · right; left; rw [← Finset.insert_erase h1, h]; simp
    · right; right; right; rw [← Finset.insert_erase h1, h]
  · rw [Finset.erase_eq_of_notMem h1] at h
    rcases h with h | h
    · left; exact h
    · right; right; left; exact h

/-- **The finite lemma** (the proof of the four-square-pyramid strict theorem on the list): for a
family `𝓙`
of at least three nonempty pairwise disjoint label sets satisfying, on labels, conditions
(i)-(iii) of the polar type weights lemma (b) (`hb`: two labels of one member lie in no common
omitted set of a facet and have the same partners, other than themselves, in the omitted pairs;
`hc`: every label of a member is omitted by a facet whose omitted labels all lie in members),
`2 N + ∑_{J ∈ 𝓙} n_J ≥ 28`. -/
theorem twenty_eight_le_labelledOmitPairs_fourSquarePyramidFacets (𝓙 : Finset (Finset (Fin 7)))
    (h3 : 3 ≤ 𝓙.card) (hne : ∀ J ∈ 𝓙, J.Nonempty)
    (hdisj : ∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, J ≠ J' → Disjoint J J')
    (hb : ∀ J ∈ 𝓙, ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' →
      (∀ s ∈ fourSquarePyramidFacets, v ∈ s ∨ v' ∈ s) ∧
      ∀ u, u ≠ v → u ≠ v' → (Finset.univ \ {v, u} ∈ fourSquarePyramidFacets ↔
        Finset.univ \ {v', u} ∈ fourSquarePyramidFacets))
    (hc : ∀ J ∈ 𝓙, ∀ v ∈ J, ∃ s ∈ fourSquarePyramidFacets, v ∉ s ∧ ∀ u ∉ s, ∃ J' ∈ 𝓙, u ∈ J') :
    28 ≤ labelledOmitPairs fourSquarePyramidFacets ∅ +
      ∑ J ∈ 𝓙, labelledOmitPairs fourSquarePyramidFacets J := by
  classical
  have hclosed : ∀ v ∈ 𝓙.biUnion id, ∃ s ∈ fourSquarePyramidFacets, v ∉ s ∧
      Finset.univ \ s ⊆ 𝓙.biUnion id := by
    intro v hv
    obtain ⟨J, hJ, hvJ⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨s, hs, hvs, hu⟩ := hc J hJ v hvJ
    refine ⟨s, hs, hvs, fun u hu' ↦ ?_⟩
    obtain ⟨J', hJ', huJ'⟩ := hu u (Finset.mem_sdiff.1 hu').2
    exact Finset.mem_biUnion.2 ⟨J', hJ', huJ'⟩
  refine le_labelledOmitPairs_add_sum_of_blocks _ {{1, 2}, {4, 5}} 𝓙 3 28 (by decide +kernel) h3
    hdisj (fun J hJ ↦ ?_) fun T hT hT𝓙 hk ↦ ?_
  · refine card_eq_one_or_mem_of_blocks _ (by decide +kernel) (by decide +kernel) (hne J hJ)
      fun v hv v' hv' hvv' ↦ ?_
    exact compat_fourSquarePyramid v v' hvv' (hb J hJ v hv v' hv' hvv').1
      (hb J hJ v hv v' hv' hvv').2
  · obtain ⟨h0, h1⟩ := labelledOmitPairs_fourSquarePyramidFacets
    have hsub := Finset.biUnion_subset_biUnion_of_subset_left id hT𝓙
    obtain ⟨c0, c1, c2, c3⟩ := closure_fourSquarePyramid _ hclosed
    have hs : ∑ v ∈ 𝓙.biUnion id \ T.biUnion id, labelledOmitPairs fourSquarePyramidFacets {v} =
        ∑ v ∈ 𝓙.biUnion id \ T.biUnion id, (![2, 4, 4, 2, 4, 4, 4] : Fin 7 → ℕ) v :=
      Finset.sum_congr rfl fun v _ ↦ h1 v
    rw [h0, hs]
    rcases subset_pair_cases hT with rfl | rfl | rfl | rfl
    · simp only [Finset.biUnion_empty, Finset.sdiff_empty, Finset.card_empty, add_zero] at hk ⊢
      have := c0 hk; omega
    · simp only [Finset.singleton_biUnion, id, Finset.card_singleton] at hk hsub ⊢
      have := c1 hsub (by omega); omega
    · simp only [Finset.singleton_biUnion, id, Finset.card_singleton] at hk hsub ⊢
      have := c2 hsub (by omega); omega
    · have hU : ({{1, 2}, {4, 5}} : Finset (Finset (Fin 7))).biUnion id = {1, 2, 4, 5} := by
        rw [Finset.biUnion_insert, Finset.singleton_biUnion]; decide
      have hc2 : ({{1, 2}, {4, 5}} : Finset (Finset (Fin 7))).card = 2 :=
        Finset.card_pair (by decide)
      rw [hU, hc2] at hk
      rw [hU] at hsub ⊢
      have := c3 hsub (by omega); omega

end KalaiD5
