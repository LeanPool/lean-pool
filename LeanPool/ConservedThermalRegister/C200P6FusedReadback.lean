/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CompactOuterNative
public import LeanPool.ConservedThermalRegister.C200WordDecoder
public import LeanPool.ConservedThermalRegister.C200P6OuterBinaryReadback

/-! # storage and readout Fused Readback -/

@[expose] public section

namespace C200.P6.Implementation
open C200.Coding.Resource.Binary
open C200.Protected.ArrayCore

private theorem nativeOps_eq {w : ℕ} (hw : 0 < w) :
    let g := (setupMeter w).1.getD (zeroWord w)
    letI := fieldOfWords hw g (selected_accepted hw)
    nativeWordOps g = fieldOps (Word w) :=
  by rfl

/-- The actual native fused readout has exactly the public output and fee for
every positive-width binary input. No loss or algebraic decoding promise is
assumed for the input. -/
theorem publicFusedReadout_exact {w n : ℕ} (hw : 0 < w) (k t : ℕ)
    (nodes samples : Fin n → Word w) :
    Public.fusedOuterReadout k t (Vector.ofFn nodes) (Vector.ofFn samples) =
      binaryWithMemory hw k t nodes samples :=
  by
  rw [binary_outer_exact]
  unfold binaryWithMemory nativeFusedRun
  dsimp only
  rw [nativeOps_eq hw]

end C200.P6.Implementation
