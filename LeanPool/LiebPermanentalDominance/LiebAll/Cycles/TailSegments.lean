/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.TailCost

/-! # Consecutive segments of the tail cost -/

public section

namespace LiebAll.Cycles.Bands

/-- The next `length` tail terms after the first `offset` terms. -/
@[expose] def tailSegment (t : Targets) (m offset : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => tailSegment t m offset j + tailTerm t m (offset + j + 141)

theorem tailCost_append (t : Targets) (m offset length : ℕ) :
    tailCost t m (offset + length) = tailCost t m offset + tailSegment t m offset length := by
  induction length with
  | zero => simp [tailSegment]
  | succ j ih =>
    rw [Nat.add_succ]
    change tailCost t m (offset + j) + tailTerm t m (offset + j + 141) =
      tailCost t m offset + (tailSegment t m offset j + tailTerm t m (offset + j + 141))
    rw [ih, Nat.add_assoc]

end LiebAll.Cycles.Bands
