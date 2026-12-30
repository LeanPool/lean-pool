/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CubicVisit

/-! # Splitting the first step of a full-strip search -/

public section

namespace LiebAll.Rank

/-- Check a window of choices for the first selected content. -/
@[expose] def initialCheck (q r D u v lo count : ℕ) : Bool :=
  let hi := 2 * q - 2
  (List.range count).all fun i =>
    let x := (q - r) + (lo + i)
    search q r D u v (q - 1) (x + 1) (down q q * (r + q + x)) (up r q * x)
      (x + 1) (hi + 1 - x) (hi + 1 - x) 0 0 (Jet.unit.push (q + x))

theorem initialCheck_append {q r D u v lo m n : ℕ}
    (left : initialCheck q r D u v lo m = true)
    (right : initialCheck q r D u v (lo + m) n = true) :
    initialCheck q r D u v lo (m + n) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases hm : i < m
  · exact List.all_eq_true.mp left i (List.mem_range.mpr hm)
  · have h := List.all_eq_true.mp right (i - m) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt hm)] using h

theorem cubicFull_of_initialCheck {q r D u v : ℕ} (hq : 1 ≤ q) (hr : r ≤ q)
    (check : initialCheck q r D u v 0 r = true) : cubicFull q r D u v = true := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [cubicFull, search]
  dsimp only
  split
  · rfl
  have he : 2 * (n + 1) - 2 + 1 - n - (n + 1 - r) = r := by omega
  rw [he]
  simpa only [initialCheck, Nat.succ_sub_one, Nat.zero_add, one_mul] using check

end LiebAll.Rank
