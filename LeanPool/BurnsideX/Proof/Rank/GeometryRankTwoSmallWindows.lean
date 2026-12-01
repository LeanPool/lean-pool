/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryUnchangedMiddleWindows
public import LeanPool.BurnsideX.Proof.Rank.GeometryChangedMiddleWindows

/-! # Actual rank-two windows without an internal long mark

These are geometric window-selection obligations for arbitrary observed
factors. They do not assume that the factor is a power or that its period
is absent. The same factor and its actual containing output window are kept.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)

include hm hn hbound hprev in
/-- Higher: select the one-sided window from the maximal common-prefix
cut of the actual output. Retain the rank-one trivial inherited prefix,
actual certification faces, common far endpoints and literal cropped gaps.
The statement concerns every observed factor without an internal long mark. -/
theorem exists_rank_two_prefix_small_interior_window
    (hnormal : RankNormalizationHypotheses m n 2)
    (hproducts : RankProductGeometryHypotheses m n 2 triangles)
    (hset : RankCanonicalSetHypotheses m n 2)
    (A a p₀ e₁ e₃ W p M₁ M₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n 2)
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n 1 a p₀ e₁ e₃)
    (hwinner : IsRankWinnerOutput n 2 (rankCanonicalForm n 1 a) W)
    (hframe : RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃)
    (v : List (Fin m × Bool)) (hv : v <:+: M₃.toWord)
    (hsmall : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n 2 (FreeGroup.mk v) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n 2 ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length)) :
    ∃ blocks : List (List (Fin m × Bool)), blocks ≠ [] ∧ blocks.length ≤ 7 ∧
      v <:+: blocks.flatten ∧ blocks.flatten <:+: W.toWord ∧
      ∀ B ∈ blocks,
        (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n 2 ∧
          B <:+: (List.replicate K b.toWord).flatten) ∨
        (∃ c d : Fin m × Bool, ∃ K L : ℕ,
          B = List.replicate K c ++ List.replicate L d) := by
  by_cases hstill : W = rankCanonicalForm n 1 a
  · obtain ⟨_, hM⟩ := hframe.middle_eq_old_output_of_unchanged hboundary hstill
    have he₃ := (hboundary.rankOne rfl).2
    have hvlen := hv.length_le
    rw [hM, he₃, FreeGroup.toWord_one, List.length_nil] at hvlen
    have hvnil : v = [] := List.length_eq_zero_iff.mp (by omega)
    let c : Fin m × Bool := (⟨0, by omega⟩, true)
    refine ⟨[[]], List.cons_ne_nil _ _, by simp, ?_, ?_, ?_⟩
    · rw [hvnil]
      exact List.nil_infix
    · exact List.nil_infix
    · intro B hB
      have hBnil : B = [] := by simpa only [List.mem_singleton] using hB
      exact Or.inr ⟨c, c, 0, 0, by rw [hBnil]; rfl⟩
  · exact exists_rank_two_prefix_small_interior_window_of_changed_frame
      m n hm hn hbound triangles hprev hnormal hproducts hset A a p₀ e₁ e₃ W p M₁ M₃
      hA ha hboundary hwinner hframe v hv hsmall hstill

end BurnsideX.Proof
