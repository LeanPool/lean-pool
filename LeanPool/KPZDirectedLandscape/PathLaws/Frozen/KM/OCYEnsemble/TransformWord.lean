/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.List.FinRange

/-! # Transform word -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- The canonical sequence of adjacent row indices for the O’Connell–Yor transform. -/
def transformWord (N : ℕ) : List (Fin N) :=
  (List.finRange N).flatMap fun k =>
    ((List.finRange (k.val + 1)).reverse).map fun i =>
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩

end PathLaws.Polymer.OCY

end
