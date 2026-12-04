/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.BitPlaneChunkedPeriodic

/-! # Chunked range empty -/

@[expose] public section
namespace Freely290.BitPlane

theorem chunkRangeCheck_empty {P width bound r j offset edges : ℕ} {target : Words}
    (h : bound = 0 ∨ bound < r) :
    rangeCheck 1 P (chunkBound P width bound r j) (chunkBase P width r j)
      offset edges target = true := by
  unfold rangeCheck
  apply ite_eq_left
  rcases h with h|h
  · left
    simp only [chunkBound, h, Nat.zero_min]
  · right
    have low : r ≤ chunkBase P width r j := Nat.le_add_left _ _
    exact lt_of_le_of_lt (Nat.min_le_left _ _) (lt_of_lt_of_le h low)

end Freely290.BitPlane
