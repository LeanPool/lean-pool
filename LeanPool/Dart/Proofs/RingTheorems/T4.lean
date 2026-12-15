/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P36.Def

/-! # Database of Ring Theory logic entry 000004 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000004`: "ring is commutative ===> ring is symmetric".

A commutative ring is symmetric in Lambek's sense: `a * b * c = 0` gives `a * c * b = 0`
immediately, since `c * b = b * c`. -/
@[dart_ring_theorem]
theorem T4 : P1 R → P36 R := by
  dsimp [P1, P36]
  intro _ a b c habc
  rwa [mul_assoc, mul_comm' c b, ← mul_assoc]

end DartLean
