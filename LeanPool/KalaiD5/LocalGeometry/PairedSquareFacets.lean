/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.LabelledFacetPairs

/-!
# The paired-square facet table and its finite bound

* `pairedSquareFacets`: the vertex label sets of the facets `Q₁, Q₂, Z₀, M_X, M_Y, M, B, D` of
  the paired square structure lemma (b), with the labels `0, 1, 2, 3, X, Y, w` written `0, …, 6`.
* `twenty_eight_le_labelledOmitPairs_pairedSquareFacets`: the proof of
  the paired square seventeen lemma (b) on the list, through two finite lemmas proved by
  `decide +kernel`, as for `thirty_two_le_labelledOmitPairs_sparseFacets`.

The list is finite combinatorics: it occurs only in conclusions and in counts of explicit lists,
never as a hypothesis of a geometric declaration.
-/

@[expose] public section

namespace KalaiD5

/-- **The facet table of the paired square structure lemma (b)**, with the labels: the square
`0 1 2 3` in cyclic order (diagonals `{0, 2}` and `{1, 3}`), the apices `X = 4`, `Y = 5`, and the
seventh vertex `w = 6`. The members are, in order, `Q₁ = 0123X`, `Q₂ = 0123Y`, `Z₀ = w03XY`,
`M_X = w23X`, `M_Y = w23Y`, `M = w2XY`, `B = 01XY` and `D = 12XY`. -/
def pairedSquareFacets : Finset (Finset (Fin 7)) :=
  {{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 3, 4, 5, 6}, {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 4, 5, 6},
   {0, 1, 4, 5}, {1, 2, 4, 5}}

-- consistency checks of the list: eight facets, five tetrahedra and three
-- with five vertices
example : pairedSquareFacets.card = 8 ∧ (pairedSquareFacets.filter (·.card = 4)).card = 5 ∧
    (pairedSquareFacets.filter (·.card = 5)).card = 3 := by
  decide +kernel
-- the omitted sets `{Y, w}, {X, w}, {1, 2}, {0, 1, Y}, {0, 1, X}, {0, 1, 3}, {2, 3, w}, {0, 3, w}`
example : pairedSquareFacets.image (Finset.univ \ ·) =
    {{5, 6}, {4, 6}, {1, 2}, {0, 1, 5}, {0, 1, 4}, {0, 1, 3}, {2, 3, 6}, {0, 3, 6}} := by
  decide +kernel
-- the facet counts `k_v` at `0, 1, 2, 3, X, Y, w`
example : (List.finRange 7).map (fun v ↦ (pairedSquareFacets.filter (v ∈ ·)).card) =
    [4, 4, 6, 5, 6, 6, 4] := by
  decide +kernel
-- the paired square seventeen lemma (a): `2 N = 18`, `n_w = 10`, `n_0 = 4`, `n_1 = 6`, the other
-- singleton counts `2`, and `n_{X,Y} = 0`
example : labelledOmitPairs pairedSquareFacets ∅ = 18 ∧
    labelledOmitPairs pairedSquareFacets {6} = 10 ∧ labelledOmitPairs pairedSquareFacets {0} = 4 ∧
    labelledOmitPairs pairedSquareFacets {1} = 6 ∧ labelledOmitPairs pairedSquareFacets {2} = 2 ∧
    labelledOmitPairs pairedSquareFacets {3} = 2 ∧ labelledOmitPairs pairedSquareFacets {4} = 2 ∧
    labelledOmitPairs pairedSquareFacets {5} = 2 ∧
    labelledOmitPairs pairedSquareFacets {4, 5} = 0 := by
  decide +kernel

/-! ### The finite lemma -/

/-- Two labels that may share a member of the family: only the apices `X, Y` (`4, 5`). -/
private theorem compat_pairedSquare : ∀ v v' : Fin 7, v ≠ v' →
    (∀ s ∈ pairedSquareFacets, v ∈ s ∨ v' ∈ s) →
    (∀ u, u ≠ v → u ≠ v' →
      (Finset.univ \ {v, u} ∈ pairedSquareFacets ↔ Finset.univ \ {v', u} ∈ pairedSquareFacets)) →
    (v = 4 ∨ v = 5) ∧ (v' = 4 ∨ v' = 5) := by
  decide +kernel

/-- The closure bound, for every candidate union `A` of the members. -/
private theorem closure_pairedSquare : ∀ A : Finset (Fin 7),
    (∀ v ∈ A, ∃ s ∈ pairedSquareFacets, v ∉ s ∧ Finset.univ \ s ⊆ A) →
    (3 ≤ A.card → 28 ≤ labelledOmitPairs pairedSquareFacets ∅ +
      ∑ v ∈ A, labelledOmitPairs pairedSquareFacets {v}) ∧
    ({4, 5} ⊆ A → 2 ≤ (A \ {4, 5}).card → 28 ≤ labelledOmitPairs pairedSquareFacets ∅ +
      ∑ v ∈ A \ {4, 5}, labelledOmitPairs pairedSquareFacets {v}) := by
  decide +kernel

/-- **The finite lemma** (the proof of the paired square seventeen lemma (b) on the list):
for a family `𝓙` of at least three nonempty pairwise disjoint label sets satisfying, on labels,
conditions (i)-(iii) of the polar type weights lemma (b) (`hb`: two labels of one member lie in no
common omitted set of a facet and have the same partners, other than themselves, in the omitted
pairs; `hc`: every label of a member is omitted by a facet whose omitted labels all lie in
members), `2 N + ∑_{J ∈ 𝓙} n_J ≥ 28`. -/
theorem twenty_eight_le_labelledOmitPairs_pairedSquareFacets (𝓙 : Finset (Finset (Fin 7)))
    (h3 : 3 ≤ 𝓙.card) (hne : ∀ J ∈ 𝓙, J.Nonempty)
    (hdisj : ∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, J ≠ J' → Disjoint J J')
    (hb : ∀ J ∈ 𝓙, ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' → (∀ s ∈ pairedSquareFacets, v ∈ s ∨ v' ∈ s) ∧
      ∀ u, u ≠ v → u ≠ v' →
        (Finset.univ \ {v, u} ∈ pairedSquareFacets ↔ Finset.univ \ {v', u} ∈ pairedSquareFacets))
    (hc : ∀ J ∈ 𝓙, ∀ v ∈ J, ∃ s ∈ pairedSquareFacets, v ∉ s ∧ ∀ u ∉ s, ∃ J' ∈ 𝓙, u ∈ J') :
    28 ≤ labelledOmitPairs pairedSquareFacets ∅ +
      ∑ J ∈ 𝓙, labelledOmitPairs pairedSquareFacets J := by
  classical
  set A := 𝓙.biUnion id with hA
  have hclosed : ∀ v ∈ A, ∃ s ∈ pairedSquareFacets, v ∉ s ∧ Finset.univ \ s ⊆ A := by
    intro v hv
    obtain ⟨J, hJ, hvJ⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨s, hs, hvs, hu⟩ := hc J hJ v hvJ
    refine ⟨s, hs, hvs, fun u hu' ↦ ?_⟩
    obtain ⟨J', hJ', huJ'⟩ := hu u (Finset.mem_sdiff.1 hu').2
    exact Finset.mem_biUnion.2 ⟨J', hJ', huJ'⟩
  -- a member with two elements is `{4, 5}`
  have hmem : ∀ J ∈ 𝓙, J.card = 1 ∨ J = {4, 5} := by
    intro J hJ
    rcases Nat.lt_or_ge J.card 2 with h | h
    · left; have := (hne J hJ).card_pos; omega
    · right
      obtain ⟨v, hv, v', hv', hvv'⟩ := Finset.one_lt_card.1 h
      have hc' := fun w (hw : w ∈ J) (w' : Fin 7) (hw' : w' ∈ J) (hww' : w ≠ w') ↦
        compat_pairedSquare w w' hww' (hb J hJ w hw w' hw' hww').1 (hb J hJ w hw w' hw' hww').2
      obtain ⟨hv45, hv'45⟩ := hc' v hv v' hv' hvv'
      refine Finset.Subset.antisymm (fun w hw ↦ ?_) ?_
      · by_cases hwv : w = v
        · subst hwv; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv45
        · obtain ⟨h1, -⟩ := hc' w hw v hv hwv
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact h1
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hv45 with rfl | rfl <;> rcases hv'45 with rfl | rfl <;> rcases hw with rfl | rfl <;>
          first | exact hv | exact hv' | exact absurd rfl hvv'
  -- the singleton members
  set 𝓙₁ := 𝓙.filter (·.card = 1) with h𝓙₁
  have hpd : ∀ 𝓚 ⊆ 𝓙, (𝓚 : Set (Finset (Fin 7))).PairwiseDisjoint id :=
    fun 𝓚 h𝓚 J hJ J' hJ' h ↦ hdisj J (h𝓚 hJ) J' (h𝓚 hJ') h
  have hsum₁ : ∑ J ∈ 𝓙₁, labelledOmitPairs pairedSquareFacets J =
      ∑ v ∈ 𝓙₁.biUnion id, labelledOmitPairs pairedSquareFacets {v} := by
    rw [Finset.sum_biUnion (hpd _ (Finset.filter_subset _ _))]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hJ).2
    simp
  have hcard₁ : (𝓙₁.biUnion id).card = 𝓙₁.card := by
    rw [Finset.card_biUnion (hpd _ (Finset.filter_subset _ _)), Finset.card_eq_sum_ones 𝓙₁]
    exact Finset.sum_congr rfl fun J hJ ↦ (Finset.mem_filter.1 hJ).2
  have hle : ∑ J ∈ 𝓙₁, labelledOmitPairs pairedSquareFacets J ≤
      ∑ J ∈ 𝓙, labelledOmitPairs pairedSquareFacets J :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  by_cases h45 : ({4, 5} : Finset (Fin 7)) ∈ 𝓙
  · have h𝓙 : 𝓙 = insert {4, 5} 𝓙₁ := by
      ext J
      simp only [Finset.mem_insert, h𝓙₁, Finset.mem_filter]
      constructor
      · intro hJ
        rcases hmem J hJ with h | rfl
        · exact Or.inr ⟨hJ, h⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hJ, -⟩) <;> assumption
    have hnot : ({4, 5} : Finset (Fin 7)) ∉ 𝓙₁ := by
      simp [h𝓙₁]
    have hcardJ : 𝓙.card = 𝓙₁.card + 1 := by rw [h𝓙, Finset.card_insert_of_notMem hnot]
    have hS : 𝓙₁.biUnion id = A \ {4, 5} := by
      rw [hA, h𝓙, Finset.biUnion_insert]
      ext v
      simp only [id, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hv
        refine ⟨Or.inr hv, fun h5 ↦ ?_⟩
        obtain ⟨J, hJ, hvJ⟩ := Finset.mem_biUnion.1 hv
        have hJ𝓙 : J ∈ 𝓙 := (Finset.mem_filter.1 hJ).1
        have hJne : J ≠ {4, 5} := fun h ↦ hnot (h ▸ hJ)
        exact Finset.disjoint_left.1 (hdisj J hJ𝓙 {4, 5} h45 hJne) hvJ h5
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
    have hsub : ({4, 5} : Finset (Fin 7)) ⊆ A := fun v hv ↦ Finset.mem_biUnion.2 ⟨_, h45, hv⟩
    have := (closure_pairedSquare A hclosed).2 hsub (by rw [← hS, hcard₁]; omega)
    rw [← hS, ← hsum₁] at this
    omega
  · have h𝓙 : 𝓙₁ = 𝓙 := by
      refine Finset.filter_true_of_mem fun J hJ ↦ ?_
      rcases hmem J hJ with h | rfl
      · exact h
      · exact absurd hJ h45
    have hS : 𝓙₁.biUnion id = A := by rw [h𝓙]
    have := (closure_pairedSquare A hclosed).1 (by rw [← hS, hcard₁, h𝓙]; exact h3)
    rw [← hS, ← hsum₁] at this
    omega

end KalaiD5
