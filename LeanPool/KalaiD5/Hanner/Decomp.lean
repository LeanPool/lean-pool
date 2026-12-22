/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Hanner.Structure

/-!
# Decomposition of Hanner polytopes of dimension at least two

A geometric Hanner polytope `HannerIn V A` with `2 ≤ dim V` is a product or a free sum of two
Hanner polytopes spanning nonzero subspaces `V₁`, `V₂` with `V₁ ⊔ V₂ = V` and `V₁ ⊓ V₂ = ⊥`
(`HannerIn.exists_decomp_of_two_le_finrank`). The proof is by induction on the derivation: the
base cases have dimension at most one, and in a product or free sum with a zero-dimensional factor
the factor is `{0}` (`HannerIn.eq_singleton_zero`), the unit of both operations
(`HannerIn.convexHull_zero_union`), so the induction hypothesis for the other factor applies.
Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Hanner decomposition**. A geometric Hanner polytope `A`
spanning a subspace `V` of dimension at least two is a product `A₁ + A₂` or a free sum
`conv (A₁ ∪ A₂)` of Hanner polytopes spanning nonzero subspaces `V₁`, `V₂` that are disjoint with
`V₁ ⊔ V₂ = V`. -/
theorem HannerIn.exists_decomp_of_two_le_finrank {V : Submodule ℝ E} {A : Set E}
    (h : HannerIn V A) (h2 : 2 ≤ finrank ℝ V) :
    ∃ (V₁ V₂ : Submodule ℝ E) (A₁ A₂ : Set E), Disjoint V₁ V₂ ∧ V₁ ⊔ V₂ = V ∧ V₁ ≠ ⊥ ∧
      V₂ ≠ ⊥ ∧ HannerIn V₁ A₁ ∧ HannerIn V₂ A₂ ∧
      (A = A₁ + A₂ ∨ A = convexHull ℝ (A₁ ∪ A₂)) := by
  induction h with
  | zero => simp at h2
  | interval hv =>
    rename_i v
    have := finrank_span_singleton (K := ℝ) hv
    omega
  | prod hA hB hVW ihA ihB =>
    rename_i V W A B
    by_cases hV : V = ⊥
    · subst hV
      rw [bot_sup_eq] at h2 ⊢
      obtain ⟨V₁, V₂, A₁, A₂, hd, hs, h1, h1', hA₁, hA₂, hAB⟩ := ihB h2
      refine ⟨V₁, V₂, A₁, A₂, hd, hs, h1, h1', hA₁, hA₂, ?_⟩
      rw [hA.eq_singleton_zero, singleton_add]
      simpa only [zero_add, image_id'] using hAB
    by_cases hW : W = ⊥
    · subst hW
      rw [sup_bot_eq] at h2 ⊢
      obtain ⟨V₁, V₂, A₁, A₂, hd, hs, h1, h1', hA₁, hA₂, hAB⟩ := ihA h2
      refine ⟨V₁, V₂, A₁, A₂, hd, hs, h1, h1', hA₁, hA₂, ?_⟩
      rw [hB.eq_singleton_zero, add_singleton]
      simpa only [add_zero, image_id'] using hAB
    exact ⟨V, W, A, B, hVW, rfl, hV, hW, hA, hB, Or.inl rfl⟩
  | freeSum hA hB hVW ihA ihB =>
    rename_i V W A B
    by_cases hV : V = ⊥
    · subst hV
      rw [bot_sup_eq] at h2 ⊢
      obtain ⟨V₁, V₂, A₁, A₂, hd, hs, h1, h1', hA₁, hA₂, hAB⟩ := ihB h2
      refine ⟨V₁, V₂, A₁, A₂, hd, hs, h1, h1', hA₁, hA₂, ?_⟩
      rwa [hA.eq_singleton_zero, hB.convexHull_zero_union]
    by_cases hW : W = ⊥
    · subst hW
      rw [sup_bot_eq] at h2 ⊢
      obtain ⟨V₁, V₂, A₁, A₂, hd, hs, h1, h1', hA₁, hA₂, hAB⟩ := ihA h2
      refine ⟨V₁, V₂, A₁, A₂, hd, hs, h1, h1', hA₁, hA₂, ?_⟩
      rwa [hB.eq_singleton_zero, union_comm, hA.convexHull_zero_union]
    exact ⟨V, W, A, B, hVW, rfl, hV, hW, hA, hB, Or.inr rfl⟩

end KalaiD5
