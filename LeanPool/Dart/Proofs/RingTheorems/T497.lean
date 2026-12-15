/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P163.Def

/-! # Database of Ring Theory logic entry 000497 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T497 : P1 R → P163 R := by
  dsimp [P1, P163]
  intro hcomm
  have := hcomm
  let : CommRing R := IsMulCommutative.instCommRing
  exact ⟨starRingOfComm⟩

end DartLean
