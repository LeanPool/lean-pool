/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200FusedBinaryPrice
public import LeanPool.ConservedThermalRegister.C200P6CompactPrimitiveReadback

/-! Exact readback for the public and native names of the shared outer decoder.
The data and fees agree for all inputs. -/

@[expose] public section

namespace C200.P6.Implementation

/-- Use the native finite-field operations in the registry's outer code. -/
def ops (a : C200.Protected.ArrayCore.Ops A) : C200.P6.Public.Ops A :=
  a

/-- Data, charged memory, and the number of field operations from the actual
fused native execution agree, on all inputs including outside the decoding radius. -/
theorem outer_execution_exact (w : ℕ) (a : C200.Protected.ArrayCore.Ops A) (k t : ℕ)
    (nodes samples : Vector A n) :
    let old := C200.Protected.ArrayCore.outerBoth w a k t nodes samples
    let new := C200.P6.Public.outerBoth w (ops a) k t nodes samples
    (old.data, old.memory, old.scalar) = (new.data, new.memory, new.scalar) :=
  rfl

end C200.P6.Implementation
