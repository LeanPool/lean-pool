/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.RingProperties.P20.Def

/-! # Database of Ring Theory logic entry 000008 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T8 : P63.left R ∨ P63.right R → P20 R := by
  dsimp [P63, P20]
  intro h
  rcases h
  · infer_instance
  · apply SymmetricRingProperty.symmetric_iff _ P20 |>.mpr
    dsimp [P20]
    infer_instance

end DartLean
