/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Basic
public import Lean.Elab.Tactic.Omega

/-! # Adjacent common labels stay inside the actual closed cuts -/

@[expose] public section

namespace ART

/-- A missing label between two closed cuts has no adjacent label
outside them. An exterior cut uses the actual first or last label bound. -/
theorem adjacent_label_mem_closed_window
    (common : Finset ℕ) (low high last x y : ℕ)
    (hLow : low = 0 ∨ low ∈ common) (hHigh : high = last ∨ high ∈ common)
    (hxLow : low ≤ x) (hxHigh : x ≤ high) (hMissing : x ∉ common)
    (hyLast : y ≤ last)
    (hAdjacent : x + 1 = y ∨ y + 1 = x) : low ≤ y ∧ y ≤ high := by
  constructor
  · by_contra hBefore
    have hx : x = low := by rcases hAdjacent with h | h <;> omega
    rcases hLow with hZero | hCommon
    · omega
    · exact hMissing (hx.symm ▸ hCommon)
  · by_contra hAfter
    have hx : x = high := by rcases hAdjacent with h | h <;> omega
    rcases hHigh with hLast | hCommon
    · omega
    · exact hMissing (hx.symm ▸ hCommon)

end ART
