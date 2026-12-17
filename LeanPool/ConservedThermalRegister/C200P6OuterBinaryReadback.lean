/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6OuterNativeReadback
public import LeanPool.ConservedThermalRegister.C200FieldMeter

/-! Exact binary specialization of the public fused-outer interface. -/

@[expose] public section

namespace C200.P6.Implementation
open C200.Coding.Resource.Binary

/-- Explicit binary operations implemented by the original native field-word
functions. It is meaningful even before a positive-width field proof. -/
def nativeWordOps {w : ℕ} (g : Word w) : C200.Protected.ArrayCore.Ops (Word w) :=
  Public.wordOps g

/-- One native binary setup call and one original fused execution give exactly
the same words and total metered fee as the public function. -/
theorem binary_outer_exact {w n : ℕ} (k t : ℕ) (nodes samples : Vector (Word w) n) :
    Public.fusedOuterReadout k t nodes samples =
      let setup := setupMeter w
      let g := setup.1.getD (zeroWord w)
      let r := C200.Protected.ArrayCore.outerBoth w (nativeWordOps g) k t nodes samples
      (r.data,
        C200.Protected.ArrayCore.paidRuntime setup.2
          (C200.Protected.ArrayCore.binaryPrimitivePrice w) r) :=
  rfl

end C200.P6.Implementation
