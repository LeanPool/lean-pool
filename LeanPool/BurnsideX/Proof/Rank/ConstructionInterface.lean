/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Interface

/-!
# Proof data retained by the selected rank construction

The public rank hypotheses do not constrain arbitrary admissible rank-one
triangles to be monochromatic. The construction separately retains the shape
proved for the family it actually selects. This is proof data, not an additional
hypothesis of the final theorem or a new mathematical representation.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The internal prefix invariant adds the established incoming-side shape of
the selected rank-one family. At rank zero that obligation is vacuous. -/
structure RankConstructionHypotheses (m n r : ℕ)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) : Prop extends
      RankHypotheses m n r triangles where
  rankOne_sides : 1 ≤ r → ∀ A ∈ canonicalWords n 1, ∀ B ∈ canonicalWords n 1,
    let (_, _, _, d₁, d₂, _) := triangles 1 A B
    (d₁ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ, a.toWord.length = 1 ∧ d₁ = a ^ k) ∧
    (d₂ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ, a.toWord.length = 1 ∧ d₂ = a ^ k)

/-- The retained shape depends only on an already constructed rank, so the
internal invariant is compatible with the same prefix-limit argument. -/
theorem RankConstructionHypotheses.congr_upto {m n r : ℕ}
    {f g : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hfg : ∀ i, i ≤ r → f i = g i) (h : RankConstructionHypotheses m n r f) :
    RankConstructionHypotheses m n r g := by
  refine { toRankHypotheses := h.toRankHypotheses.congr_upto hfg, rankOne_sides := ?_ }
  intro hr A hA B hB
  simpa only [hfg 1 hr] using h.rankOne_sides hr A hA B hB

end BurnsideX.Proof
