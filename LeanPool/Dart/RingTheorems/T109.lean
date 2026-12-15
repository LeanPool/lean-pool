/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P43.Def
public import LeanPool.Dart.RingProperties.P63.Def

/-! # Database of Ring Theory logic entry 000109 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T109 : P43 R → P63.left R ∧ P63.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P43, P63]
  intro h
  exact isArtinian_of_finite

end DartLean
