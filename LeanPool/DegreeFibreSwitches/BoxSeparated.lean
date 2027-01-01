/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoSplit

/-! # The odd-trail witness with a specified total budget

The full-width proof also applies when each pair was used at most twice.
After opposite colours cancel, the discrepancy can only have decreased.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {a : Fin n} {u v : List (Fin n)}

theorem broken_of_separated {k : Nat} (h : Separated c a u v)
    (hl : u.length + v.length + 2 ≤ k) : Broken (Fits c) k := by
  have wide : SplitOdd c a u v :=
    ⟨h.1, h.2.1, ⟨h.2.2.1.1, fun e =>
      Nat.le_trans (h.2.2.1.2 e) (Nat.min_le_left _ _)⟩, h.2.2.2⟩
  obtain ⟨X, Y, x, y, same, bad, U, R, B, r, b, ap, le⟩ := split_broken wide
  exact ⟨X, Y, x, y, same, bad, U, R, B, r, b, ap, Nat.le_trans le hl⟩

end DegreeBox
