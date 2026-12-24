/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CheckOffsets
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveTypes

/-! # Checking the first search step -/

public section

namespace LiebAll.Rank.Twelve

/-- Checks the branch of the width-twelve search determined by its first entry. -/
@[expose] def firstChoice (exceptions : List (List ℕ)) (i : ℕ) : Bool :=
  let x := 2 + i
  visit exceptions 11 (x + 1) (down 12 12 * (22 + x)) (up 10 12 * x) (x + 1)
    (Samples.unit.push x) (Jet.unit.push (12 + x)) [x]

theorem scan_of_firstChoices {exceptions : List (List ℕ)}
    (checked : checkOffsets (firstChoice exceptions) 0 10 = true) : scan exceptions = true := by
  rw [scan, visit]
  split
  · rfl
  simpa only [checkOffsets, firstChoice, Nat.zero_add, one_mul] using checked

end LiebAll.Rank.Twelve
