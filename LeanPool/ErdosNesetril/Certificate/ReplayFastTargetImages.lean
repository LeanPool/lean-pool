/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets

/-! Use backtracking to generate graph relabelings for the seven-vertex target check. -/

@[expose] public section

namespace EN.Certificate

/-- The incremental enumeration already certifies each automorphism. -/
def fastTargetImages (m : ActiveMask 5) : List (Array ℕ) := backtrackImages m

/-- Check seven-vertex target keys using the computed backtracking images. -/
abbrev sevenTargetsWithFastImagesOK := sevenTargetsWithImagesOK

theorem sevenTargetsWithFastImagesOK_sound (m : ActiveMask 5)
    (hmin : ∀ p, m ≤ permuteMask m p) (images : List (Array ℕ))
    (himages : fastTargetImages m = images) (targets : List PatternKey)
    (h : sevenTargetsWithFastImagesOK m images targets = true) :
    ∀ key ∈ targets, ∃ K, serialize K = key := by
  apply sharedTargetsOK_seven_sound m hmin targets
  rw [← himages] at h
  exact h

end EN.Certificate
