/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6CompactPrimitiveReadback
public import LeanPool.ConservedThermalRegister.C200ProtectedDPModel

/-! # storage and readout Tagged read-only memory Readback -/

@[expose] public section

namespace C200.P6.Denotation
open C200.Protected.Gates (mux branch readPin readTag readBank)
open C200.Coding.InnerBits (chooseBit branchIndex wireRead lowBit)

private theorem mux_value (s a b : Bool) : mux s a b = (chooseBit s a b, 4) := by
  cases s <;> rfl

private theorem branch_value {h : ℕ} (i : Fin (2 ^ h)) (b : Bool) :
    branch i b = branchIndex i b :=
  Fin.ext rfl

private theorem readPin_wireRead (h : ℕ) (t : Fin (2 ^ h) → Bool) (a : List Bool) :
    readPin h t a = wireRead h t a := by
  induction h generalizing a with
  | zero => simp [readPin, wireRead]
  | succ h ih => simp only [readPin, wireRead, ih, mux_value, branch_value, lowBit]

private theorem tag_exact (h : ℕ) (t : Fin (2 ^ h) → List Bool) (a : List Bool) (i : ℕ) :
    readTag h t a i = ((t (romAddress h a))[i]?, 2 * romFee h + 2) :=
  by
  simp only [readTag, readPin_wireRead, ← rom_exact, rom]
  cases (t (romAddress h a))[i]? <;> simp [two_mul]

private theorem get_prefix {A : Type u} (a : List A) (w : ℕ) :
    (List.range w).filterMap (fun i => a[i]?) = a.take w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.range_succ, List.filterMap_append, ih]
    by_cases fit : w < a.length
    · rw [List.take_succ_eq_append_getElem fit]
      simp [List.getElem?_eq_getElem fit]
    · have le : a.length ≤ w := Nat.le_of_not_gt fit
      rw [List.take_of_length_le le, List.take_of_length_le (le.trans (Nat.le_succ w))]
      simp [List.getElem?_eq_none le]

/-- The exact validity-preserving ROM. Its output has only stored bits, and
every requested lane is charged even if blank. -/
theorem taggedBank_exact (h w : ℕ) (t : Fin (2 ^ h) → List Bool) (a : List Bool) :
    taggedBank h w t a = readBank h w t a := by
  simp only [taggedBank, readBank, tag_exact, List.filterMap_map, List.map_map,
    Function.comp_def, get_prefix, List.map_const', List.length_range, List.sum_replicate,
    Nat.nsmul_eq_mul]

end C200.P6.Denotation
