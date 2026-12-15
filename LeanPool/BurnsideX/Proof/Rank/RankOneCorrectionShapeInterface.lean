/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Definitions

/-! # Proof data for the shape of one rank-one correcting triangle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The two incoming constant runs and the derived outgoing two-run word
of one chosen rank-one correcting triangle. All sides are parameters; the
fields carry proofs only, not an implementation or a selected family. -/
structure RankOneCorrectionShapeHypotheses (m : ℕ)
    (d₁ d₂ d₃ : FreeGroup (Fin m)) : Prop where
  left : ∃ c : Fin m × Bool, ∃ K : ℕ, d₁.toWord = List.replicate K c
  right : ∃ c : Fin m × Bool, ∃ K : ℕ, d₂.toWord = List.replicate K c
  output : ∃ c d : Fin m × Bool, ∃ K L : ℕ,
    d₃.toWord = List.replicate K c ++ List.replicate L d

end BurnsideX.Proof
