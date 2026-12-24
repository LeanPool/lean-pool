/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BinaryArithmetic
public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel

/-! The routing and inner-machine bit words have the same encoding and value. -/

@[expose] public section

namespace C200.P6.Denotation

/-- Both encoders produce the same fixed-width little-endian word. -/
theorem bitsOf_exact (width number : ℕ) :
    Public.Routing.bitsOf width number = C200.Coding.InnerBits.word width number := by
  induction width generalizing number with
  | zero => rfl
  | succ width ih => simp only [Public.Routing.bitsOf, C200.Coding.InnerBits.word, ih]

/-- Both decoders give the same value for any little-endian word. -/
theorem value_exact (bits : List Bool) :
    Public.Routing.value bits = C200.Coding.InnerBits.value bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [Public.Routing.value, C200.Coding.InnerBits.value, ih]

end C200.P6.Denotation
