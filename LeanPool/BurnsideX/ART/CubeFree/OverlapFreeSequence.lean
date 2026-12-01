/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.CubeFree.Basic
public import LeanPool.BurnsideX.ART.Word.OverlapFree
public import LeanPool.BurnsideX.ART.Word.ThueMorseSeq

/-!
# An explicit overlap-free binary sequence and its elementary consequences

The Thue–Morse sequence supplies the overlap-free input used by both
certification and infinitude. Its construction and proof are independent of
these applications.
-/

@[expose] public section

namespace ART

/-- Existence of a binary sequence with no block of length
`2 * period + 1` having positive period `period`. This is the contiguous `BBb`
avoidance cited at ART.tex line 1895 (Choffrut--Karhumäki), also compatible with
the Fife reference at the final infinitude argument. The explicit witness is
the Thue–Morse sequence, whose overlap avoidance is proved independently. -/
theorem exists_overlapFree_binary :
    ∃ s : ℕ → Bool, ∀ start period, 0 < period →
      ∃ j, j ≤ period ∧ s (start + j) ≠ s (start + period + j) := by
  use ThueMorseSeq
  exact ThueMorseSeq.overlapFree

/-- Every finite prefix of an explicitly overlap-free sequence is cube-free,
using the independently proved period-block argument. -/
theorem isCubeFree_prefix_of_overlapFree {α : Type*} (s : ℕ → α)
    (havoid : ∀ start period, 0 < period →
      ∃ j, j ≤ period ∧ s (start + j) ≠ s (start + period + j)) (N : ℕ) :
    IsCubeFree (List.ofFn (fun i : Fin N => s i)) := by
  exact (isCubeFree_iff _).mpr (OverlapFree.no_cube_prefix s havoid N)

end ART
