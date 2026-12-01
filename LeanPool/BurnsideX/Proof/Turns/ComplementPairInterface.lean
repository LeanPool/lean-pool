/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness

/-! # One actual bounded original side and its designated inverse diagram -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Proof data for the SAME pair of actual opposite marked turns. The
upper bound is imposed only on the original side. All words and roots are
parameters, and the diagram records their actual correcting cuts. -/
structure RankMarkedComplementPairHypotheses (m n r : ℕ)
    (A B : FreeGroup (Fin m))
    (original observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (a b : FreeGroup (Fin m)) : Prop where
  source_canonical : A ∈ canonicalWords n (r - 1)
  target_canonical : B ∈ canonicalWords n (r - 1)
  original_maximal : IsMaximalRankOccurrence n r A original.1 original.2.1 original.2.2
  original_relator : a ^ n ∈ relators n r
  original_fractional : ∃ K : ℕ, original.2.1 <+: (List.replicate K a.toWord).flatten
  original_lower : 16 * a.toWord.length ≤ original.2.1.length
  original_upper : original.2.1.length ≤ (n - 46) * a.toWord.length
  observer_maximal : IsMaximalRankOccurrence n r B observer.1 observer.2.1 observer.2.2
  observer_relator : b ^ n ∈ relators n r
  observer_fractional : ∃ K : ℕ, observer.2.1 <+: (List.replicate K b.toWord).flatten
  period_length : b.toWord.length = a.toWord.length
  observer_lower : 16 * a.toWord.length ≤ observer.2.1.length
  forward : B = rankCanonicalForm n (r - 1)
    (FreeGroup.mk original.1 * (a ^ n)⁻¹ * FreeGroup.mk original.2.1 * FreeGroup.mk original.2.2)
  backward : A = rankCanonicalForm n (r - 1)
    (FreeGroup.mk observer.1 * (b ^ n)⁻¹ * FreeGroup.mk observer.2.1 * FreeGroup.mk observer.2.2)
  diagram : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
    RankComplementDiagramHypotheses m n r original.1
      ((a ^ n)⁻¹ * FreeGroup.mk original.2.1).toWord B p d₁ d₂ d₃ e b middle tail
      observer a.toWord.length

end BurnsideX.Proof
