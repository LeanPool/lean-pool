/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Mordell.Equations
public import LeanPool.BealConjecture.Mordell.Sound
public import LeanPool.BealConjecture.Mordell.Fast

/-! # From successful tape reduction to exclusion on an interval -/

namespace OAI.NumberTheory.Beal.Mordell

/-- A tape accepted by the fast checker certifies the entire key interval. -/
public theorem certify {l r : ℕ} (tape : ℕ) (h : Check.fast l r tape = 1) : Chunk l r := by
  rw [Check.fast_eq] at h
  exact Check.sound ⟨tape, h.trans_ne Nat.one_ne_zero⟩

end OAI.NumberTheory.Beal.Mordell
