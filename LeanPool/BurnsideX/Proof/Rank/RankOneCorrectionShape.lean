/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.ConstructionInterface
public import LeanPool.BurnsideX.Proof.Rank.RankOneCorrectionShapeInterface
public import LeanPool.BurnsideX.Proof.Rank.RankOneTwoRunCorrections

/-! # Shape proofs retained for an actual selected rank-one correction

All sides are parameters. This bundle records only propositions about them;
it does not define a triangle, a selected family or a normalization operation.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The shape retained by the construction already supplies the constant
word witnesses, including a trivial side. -/
theorem exists_constant_word_of_rankOne_side {m : ℕ} (hm : 0 < m)
    (D : FreeGroup (Fin m))
    (hshape : D = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ,
      a.toWord.length = 1 ∧ D = a ^ k) :
    ∃ c : Fin m × Bool, ∃ K : ℕ, D.toWord = List.replicate K c := by
  rcases hshape with hD | ⟨a, k, ha, hD⟩
  · exact ⟨(⟨0, hm⟩, true), 0, by rw [hD]; rfl⟩
  · exact exists_monochromatic_word_of_zpow_single_letter a D ha (k : ℤ)
      (by rw [zpow_natCast]; exact hD)

/-- Every actual selected old correction has this proof bundle. The
existing construction invariant suffices; no extra global field is assumed. -/
theorem rankOne_selected_correction_shape {m n : ℕ} (hm : 0 < m) (hn : Odd n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankConstructionHypotheses m n 1 triangles)
    (A B p q X d₁ d₂ d₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n 1) (hB : B ∈ canonicalWords n 1)
    (hselected : triangles 1 A B = (p, q, X, d₁, d₂, d₃)) :
    RankOneCorrectionShapeHypotheses m d₁ d₂ d₃ := by
  have hreal := (h.triangle A hA B hB).1
  have hshape := h.rankOne_sides le_rfl A hA B hB
  rw [hselected] at hreal hshape
  have hleft := exists_constant_word_of_rankOne_side hm d₁ hshape.1
  have hright := exists_constant_word_of_rankOne_side hm d₂ hshape.2
  exact ⟨hleft, hright,
    rankOne_triangle_outgoing_two_constant_runs n hn A B p q X d₁ d₂ d₃
      hA hB hreal hleft hright⟩

end BurnsideX.Proof
