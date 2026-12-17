/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ProtectedGateModel
public import LeanPool.ConservedThermalRegister.C200BinaryArithmetic

/-! # Bit-for-bit and gate-for-gate substitution of independent arithmetic tapes -/

@[expose] public section

namespace C200.Protected.Gates
open C200.Coding.InnerBits

theorem column_exact (x y c : Bool) : addColumn x y c = (addBit x y c, carryBit x y c, 6) :=
  rfl

/-- The compact straight-line gate evaluation reproduces every bit and exactly
    the cost charged inside the original v30 decoder/constructor word addition. -/
theorem ripple_exact (a b : List Bool) (c : Bool) :
    ripple a b c = C200.Coding.InnerBits.plus a b c := by
  induction a, b, c using ripple.induct with
  | case1 c => simp [ripple, C200.Coding.InnerBits.plus]
  | case2 y ys c col
    ih =>
    simp only [ripple, C200.Coding.InnerBits.plus, column_exact]
    simpa [col, column_exact] using
      congrArg (fun z : List Bool × Nat => (addBit false y c :: z.1, z.2 + 6)) ih
  | case3 x xs c col
    ih =>
    simp only [ripple, C200.Coding.InnerBits.plus, column_exact]
    simpa [col, column_exact] using
      congrArg (fun z : List Bool × Nat => (addBit x false c :: z.1, z.2 + 6)) ih
  | case4 x xs y ys c col
    ih =>
    simp only [ripple, C200.Coding.InnerBits.plus, column_exact]
    simpa [col, column_exact] using
      congrArg (fun z : List Bool × Nat => (addBit x y c :: z.1, z.2 + 6)) ih

/-- The same bit list and operation count are recovered even for unusual word
    lengths, leading zeros, and either branch at every multiplier cell. -/
theorem multiply_exact (a b : List Bool) : multiply a b = C200.Coding.InnerBits.times a b :=
  by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [multiply, C200.Coding.InnerBits.times, ih, ripple_exact]

/-- Independently executed arithmetic is polynomial in its true input tape lengths. -/
theorem multiply_cost (a b : List Bool) :
    (multiply a b).2 ≤ a.length * (6 * (b.length + 2 * a.length) + 1) :=
  by
  rw [multiply_exact]
  exact times_gates a b

end C200.Protected.Gates
