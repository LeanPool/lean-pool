/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge

/-! Relate a slice of a concatenated list to its position within one constituent window. -/

@[expose] public section

namespace EN.Certificate

/-- Reduce a drop-and-take to a window with a known preceding length. The
window may be a single page or a concatenation of overlapping pages. -/
theorem replayTakeDrop_from_window {α : Type*} (before window after : List α)
    (lead offset count : ℕ) (hbefore : before.length = lead)
    (hwindow : offset + count ≤ window.length) :
    ((before ++ (window ++ after)).drop (lead + offset)).take count =
      (window.drop offset).take count := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show lead + offset - before.length = offset by omega]
  rw [List.drop_append_of_le_length (by omega)]
  exact List.take_append_of_le_length (by rw [List.length_drop]; omega)

end EN.Certificate
