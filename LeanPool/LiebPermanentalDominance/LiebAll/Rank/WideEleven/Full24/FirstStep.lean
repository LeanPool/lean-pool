/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CheckOffsets
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Certificate

/-! # Checking the first search step -/

public section

namespace LiebAll.Rank

/-- Runs the full-strip check with the first selected entry fixed. -/
@[expose] def firstChoice (q r D i : ℕ) : Bool :=
  let x := (q - r) + i
  let hi := 2 * q - 2
  visit (r + q) q hi D (up r q * down q q) (q - 1) (x + 1)
    (down q q * (r + q + x)) (up r q * x) (x + 1) (hi + 1 - x) (q + x)

theorem fullCheck_of_firstChoices {q r D : ℕ} (hq : 1 ≤ q) (hr : r ≤ q)
    (checked : checkOffsets (firstChoice q r D) 0 r = true) : fullCheck q r D = true := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [fullCheck, visit]
  split
  · rfl
  have he : 2 * (n + 1) - 2 + 1 - n - (n + 1 - r) = r := by omega
  rw [he]
  simpa only [checkOffsets, firstChoice, Nat.succ_sub_one, Nat.zero_add, one_mul] using checked

end LiebAll.Rank
