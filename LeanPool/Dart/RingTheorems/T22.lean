/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.RingProperties.P66.Def

/-! # Database of Ring Theory logic entry 000022 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T22 : P5 R → P66.left R ∧ P66.right R := by
  dsimp [P5, P66]
  intro h
  exact ⟨inferInstance, inferInstance⟩

end DartLean
