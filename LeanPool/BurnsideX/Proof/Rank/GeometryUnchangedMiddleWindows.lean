/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerFrameInterface
public import LeanPool.BurnsideX.Proof.Rank.SmallGapInterface

/-! # The actual middle when no outside winner cut has changed -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- In the one-sided case equality of the actual output already forces
the maximal retained prefix to be the inherited prefix. The middle is the
inherited outgoing side, rather than an independently chosen free word. -/
theorem RankMaximalPrefixFrameHypotheses.middle_eq_old_output_of_unchanged
    {m n r : ℕ} {a p₀ e₁ e₃ W p M₁ M₃ : FreeGroup (Fin m)}
    (h : RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃)
    (hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃)
    (hW : W = rankCanonicalForm n r a) : p = p₀ ∧ M₃ = e₃ := by
  have hpre : p₀.toWord <+: W.toWord := ⟨e₃.toWord, by rw [hW, hboundary.output]⟩
  have hmax := h.maximal_prefix p₀.toWord (List.prefix_refl _) hpre
  obtain ⟨tail, htail⟩ := h.retained_prefix
  have hlen := congrArg List.length htail
  simp only [List.length_append] at hlen
  have hnil : tail = [] := List.length_eq_zero_iff.mp (by omega)
  have hp : p = p₀ := FreeGroup.toWord_injective
    (by simpa only [hnil, List.append_nil] using htail)
  refine ⟨hp, FreeGroup.toWord_injective (List.append_cancel_left (as := p₀.toWord) ?_)⟩
  have hw := h.word
  rw [hW, hp] at hw
  exact hw.symm.trans hboundary.output

end BurnsideX.Proof
