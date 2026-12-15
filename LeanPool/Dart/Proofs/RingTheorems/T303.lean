/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P54.Def
public import LeanPool.Dart.RingProperties.P113.Def

/-! # Database of Ring Theory logic entry 000303 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T303 : P54 R → P113 R := by
  dsimp [P54]
  intro hfield
  let : Field R := hfield.toField
  exact P113.of_field R

end DartLean
