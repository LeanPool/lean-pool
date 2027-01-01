/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FourSquarePyramidFacets

/-!
# The zero-square facet table and its finite bound

* `zeroSquarePolarFacets`: for each vertex of the facet `F` of the zero-square structure theorem,
  the
  labels of the facets of `F` containing it, with the facets `p, q, a₁, a₂, a₃, b₁, b₂, b₃`
  written `0, …, 7`.
* `twenty_six_le_labelledOmitPairs_zeroSquarePolarFacets`: the proof of
  the zero-square antipodes bound on the list, through finite lemmas proved by `decide +kernel` and
  the
  bookkeeping `card_eq_one_or_mem_of_blocks` and `le_labelledOmitPairs_add_sum_of_blocks` of
  `FourSquarePyramidFacets.lean`.

The list is finite combinatorics: it occurs only in conclusions and in counts of explicit lists,
never as a hypothesis of a geometric declaration.
-/

@[expose] public section

namespace KalaiD5

/-- **The incidence table**, with the labels
`p, q, a₁, a₂, a₃, b₁, b₂, b₃` of the facets of `F` written `0, …, 7`: for each of the vertices
`x, y, y', x', s_p, s_q, j₁, j₂` of `F`, the set of labels of the facets containing it. These are
the facets
`pA, qA, pB, qB, Q_p, Q_q, J₁, J₂` of the polar `H = F°`. -/
def zeroSquarePolarFacets : Finset (Finset (Fin 8)) :=
  {{0, 2, 3, 4}, {1, 2, 3, 4}, {0, 5, 6, 7}, {1, 5, 6, 7}, {0, 2, 3, 5, 6}, {1, 2, 3, 5, 6},
   {0, 1, 2, 4, 5, 7}, {0, 1, 3, 4, 6, 7}}

/-! ### Consistency checks of the list -/

/-- Eight members, of sizes `4, 4, 4, 4, 5, 5, 6, 6`. -/
private theorem card_zeroSquarePolarFacets : zeroSquarePolarFacets.card = 8 ∧
    (zeroSquarePolarFacets.filter (·.card = 4)).card = 4 ∧
    (zeroSquarePolarFacets.filter (·.card = 5)).card = 2 ∧
    (zeroSquarePolarFacets.filter (·.card = 6)).card = 2 := by
  decide +kernel

/-- The facets `p, q`, `a₁, a₂, a₃`, `b₁, b₂, b₃` of `F` have `5, 5`, `5, 5, 4`, `5, 5, 4`
vertices, and exactly two unordered pairs of vertices have no common facet. -/
private theorem facetSizes_zeroSquarePolarFacets :
    (List.finRange 8).map (fun i ↦ (zeroSquarePolarFacets.filter (i ∈ ·)).card) =
      [5, 5, 5, 5, 4, 5, 5, 4] ∧
    ((zeroSquarePolarFacets ×ˢ zeroSquarePolarFacets).filter
      (fun st ↦ Disjoint st.1 st.2)).card = 4 := by
  decide +kernel

/-- `n_{pq} = 0`. -/
private theorem labelledOmitPairs_zeroSquarePolarFacets_block :
    labelledOmitPairs zeroSquarePolarFacets {0, 1} = 0 := by
  decide +kernel

/-! ### The antipodes bound on the list -/

/-- Two labels that may share a member: `p, q`. -/
private theorem compat_zeroSquare : ∀ v v' : Fin 8, v ≠ v' →
    (∀ s ∈ zeroSquarePolarFacets, v ∈ s ∨ v' ∈ s) →
    (∀ u, u ≠ v → u ≠ v' → (Finset.univ \ {v, u} ∈ zeroSquarePolarFacets ↔
      Finset.univ \ {v', u} ∈ zeroSquarePolarFacets)) →
    ∃ B ∈ ({{0, 1}} : Finset (Finset (Fin 8))), v ∈ B ∧ v' ∈ B := by
  decide +kernel

/-- The cover count `2c_∅ = 14` and the singleton counts `n_v` on the list:
`n_p = n_q = 2`, the other six `4`. -/
private theorem labelledOmitPairs_zeroSquarePolarFacets :
    labelledOmitPairs zeroSquarePolarFacets ∅ = 14 ∧ ∀ v : Fin 8,
      labelledOmitPairs zeroSquarePolarFacets {v} = (![2, 2, 4, 4, 4, 4, 4, 4] : Fin 8 → ℕ) v := by
  decide +kernel

/-- The bound for every candidate union `A` of the members, with and without the block member
`{p, q}`: the singleton members contribute at least `12`. -/
private theorem bound_zeroSquare : ∀ A : Finset (Fin 8),
    (4 ≤ A.card → 12 ≤ ∑ v ∈ A, (![2, 2, 4, 4, 4, 4, 4, 4] : Fin 8 → ℕ) v) ∧
    ({0, 1} ⊆ A → 3 ≤ (A \ {0, 1}).card →
      12 ≤ ∑ v ∈ A \ {0, 1}, (![2, 2, 4, 4, 4, 4, 4, 4] : Fin 8 → ℕ) v) := by
  decide +kernel

/-- **The finite lemma** (the zero-square antipodes bound on the list): for a
family `𝓙` of at least four nonempty pairwise disjoint label sets satisfying, on labels,
condition (ii) of the zero-set family characterisation (`hb`: two labels of one member lie in no
common
omitted set of a member of the list and have the same partners, other than themselves, in the
omitted pairs), `2c_∅ + ∑_{J ∈ 𝓙} n_J ≥ 26`. -/
theorem twenty_six_le_labelledOmitPairs_zeroSquarePolarFacets (𝓙 : Finset (Finset (Fin 8)))
    (h4 : 4 ≤ 𝓙.card) (hne : ∀ J ∈ 𝓙, J.Nonempty)
    (hdisj : ∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, J ≠ J' → Disjoint J J')
    (hb : ∀ J ∈ 𝓙, ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' →
      (∀ s ∈ zeroSquarePolarFacets, v ∈ s ∨ v' ∈ s) ∧
      ∀ u, u ≠ v → u ≠ v' → (Finset.univ \ {v, u} ∈ zeroSquarePolarFacets ↔
        Finset.univ \ {v', u} ∈ zeroSquarePolarFacets)) :
    26 ≤ labelledOmitPairs zeroSquarePolarFacets ∅ +
      ∑ J ∈ 𝓙, labelledOmitPairs zeroSquarePolarFacets J := by
  classical
  refine le_labelledOmitPairs_add_sum_of_blocks _ {{0, 1}} 𝓙 4 26 (by decide +kernel) h4 hdisj
    (fun J hJ ↦ ?_) fun T hT hT𝓙 hk ↦ ?_
  · refine card_eq_one_or_mem_of_blocks _ (by decide +kernel) (by decide +kernel) (hne J hJ)
      fun v hv v' hv' hvv' ↦ ?_
    exact compat_zeroSquare v v' hvv' (hb J hJ v hv v' hv' hvv').1 (hb J hJ v hv v' hv' hvv').2
  · obtain ⟨h0, h1⟩ := labelledOmitPairs_zeroSquarePolarFacets
    have hsub := Finset.biUnion_subset_biUnion_of_subset_left id hT𝓙
    obtain ⟨c0, c1⟩ := bound_zeroSquare (𝓙.biUnion id)
    have hs : ∑ v ∈ 𝓙.biUnion id \ T.biUnion id, labelledOmitPairs zeroSquarePolarFacets {v} =
        ∑ v ∈ 𝓙.biUnion id \ T.biUnion id, (![2, 2, 4, 4, 4, 4, 4, 4] : Fin 8 → ℕ) v :=
      Finset.sum_congr rfl fun v _ ↦ h1 v
    rw [h0, hs]
    rcases Finset.subset_singleton_iff.1 hT with rfl | rfl
    · simp only [Finset.biUnion_empty, Finset.sdiff_empty, Finset.card_empty, add_zero] at hk ⊢
      have := c0 hk; omega
    · simp only [Finset.singleton_biUnion, id, Finset.card_singleton] at hk hsub ⊢
      have := c1 hsub (by omega); omega

end KalaiD5
