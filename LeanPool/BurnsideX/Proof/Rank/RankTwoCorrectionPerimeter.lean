/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Definitions

/-! # The actual periodic and correction pieces on a rank-two perimeter -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- All perimeter words and the correction-provenance predicate are
parameters. Empty endpoint pieces are permitted, with the same physical
outer cuts in the output. This structure constructs no correcting data. -/
structure RankTwoCorrectionPerimeterHypotheses (m n : ℕ)
    (W : FreeGroup (Fin m)) (v : List (Fin m × Bool))
    (L u W₀ D z E W₁ w R : List (Fin m × Bool))
    (correction : List (Fin m × Bool) → Prop) : Prop where
  word : W.toWord = L ++ u ++ W₀ ++ D ++ z ++ E ++ W₁ ++ w ++ R
  observed : v <:+: u ++ W₀ ++ D ++ z ++ E ++ W₁ ++ w
  periodic : ∀ B ∈ [u, z, w], ∃ b : FreeGroup (Fin m), ∃ K : ℕ,
    b ^ n ∈ relators n 2 ∧ B <:+: (List.replicate K b.toWord).flatten
  corrections : ∀ B ∈ [W₀, D, E, W₁], correction B

/-- Retain the literal seven pieces. Their provenance is carried through
unchanged, so their rank-one shapes may be projected separately. -/
theorem RankTwoCorrectionPerimeterHypotheses.to_blocks {m n : ℕ}
    {W : FreeGroup (Fin m)} {v L u W₀ D z E W₁ w R : List (Fin m × Bool)}
    {correction : List (Fin m × Bool) → Prop}
    (h : RankTwoCorrectionPerimeterHypotheses m n W v L u W₀ D z E W₁ w R correction) :
    ∃ blocks : List (List (Fin m × Bool)), blocks ≠ [] ∧ blocks.length ≤ 7 ∧
      v <:+: blocks.flatten ∧ blocks.flatten <:+: W.toWord ∧ ∀ B ∈ blocks,
        (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n 2 ∧
          B <:+: (List.replicate K b.toWord).flatten) ∨ correction B := by
  refine ⟨[u, W₀, D, z, E, W₁, w], List.cons_ne_nil _ _, by simp, ?_, ?_, ?_⟩
  · simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
      using h.observed
  · refine ⟨L, R, ?_⟩
    simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
      using h.word.symm
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (h.periodic _ (by simp))
    · exact Or.inr (h.corrections _ (by simp))
    · exact Or.inr (h.corrections _ (by simp))
    · exact Or.inl (h.periodic _ (by simp))
    · exact Or.inr (h.corrections _ (by simp))
    · exact Or.inr (h.corrections _ (by simp))
    · exact Or.inl (h.periodic _ (by simp))

end BurnsideX.Proof
