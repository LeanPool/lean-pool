/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P40.Def

/-! # Database of Ring Theory logic entry 000003 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000003`: "ring is commutative ⟹ ring is Abelian".

Here "Abelian" is the noncommutative-ring-theory sense of `P40` (every idempotent is central),
not "abelian group". In a commutative ring *every* element is central, so in particular every
idempotent is, and the idempotence hypothesis is not even needed. -/
@[dart_ring_theorem]
theorem T3 : P1 R → P40 R := by
  dsimp [P1, P40]
  intro h e _ x
  exact mul_comm' e x

end DartLean
