/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P3.Def
public import LeanPool.Dart.RingProperties.P4.Def
public import LeanPool.Dart.RingProperties.P63.Def

/-! # Database of Ring Theory logic entry 000208 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T208 : P4 R ↔ P3 R ∧ P63.left R := by
  dsimp [P4, P3, P63]
  rfl

end DartLean
