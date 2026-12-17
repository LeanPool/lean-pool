/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Data.List.Range

/-! # Boolean checks on adjacent integer intervals -/

public section

namespace LiebAll.Rank

/-- Checks a contiguous block of choices in a strip search. -/
@[expose] def checkOffsets (f : ℕ → Bool) (lo count : ℕ) : Bool :=
  (List.range count).all fun i => f (lo + i)

theorem checkOffsets_append {f : ℕ → Bool} {lo m n : ℕ}
    (left : checkOffsets f lo m = true) (right : checkOffsets f (lo + m) n = true) :
    checkOffsets f lo (m + n) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases hm : i < m
  · exact List.all_eq_true.mp left i (List.mem_range.mpr hm)
  · have h := List.all_eq_true.mp right (i - m) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt hm)] using h

end LiebAll.Rank
