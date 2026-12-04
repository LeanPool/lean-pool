/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P68.Def

/-! # Database of Ring Theory logic entry 000052 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T52 : P68.right R ↔ P67.right R ∧ P8 R := by
  rw [P8.coe_apply _, P8.symmetric_iff R]
  dsimp [P8, P67, P68]
  exact And.comm

end DartLean
