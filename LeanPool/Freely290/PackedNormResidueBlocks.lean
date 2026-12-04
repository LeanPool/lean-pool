/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PackedNormResidue

/-! # Packed norm residue blocks -/

@[expose] public section
namespace Freely290

theorem normResidueBits_append (xs ys : List ℕ) :
    normResidueBits (xs ++ ys) = normResidueBits xs ||| normResidueBits ys := by
  induction xs with
  | nil => simp [normResidueBits]
  | cons x xs ih => simp only [List.cons_append, normResidueBits, ih, Nat.or_assoc]

end Freely290
