/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P42.Def

public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! # Database of Ring Theory logic entry 000005 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Commutative ⟹ stably finite: `instIsStablyFiniteRingOfCommSemiring` applies once we build a
`CommRing R` instance out of the commutativity witness. -/
@[dart_ring_theorem]
theorem T5 : P1 R → P42 R := by
  dsimp [P1, P42]
  intro h
  let : CommRing R := IsMulCommutative.instCommRing
  infer_instance

end DartLean
