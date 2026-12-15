/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P65.Def
public import LeanPool.Dart.RingProperties.P66.Def

/-! # Database of Ring Theory logic entry 000050 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T50 : P65.left R ↔ P8 R ∧ P66.left R := by
  dsimp [P8, P65, P66]
  exact Iff.rfl

end DartLean
