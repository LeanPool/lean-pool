/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P4.Def
public import LeanPool.Dart.RingProperties.P5.Def

/-! # Database of Ring Theory logic entry 000161 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T161 : P4 R → P5 R := by
  dsimp [P4, P5] at ⊢
  rintro ⟨a, b⟩
  exact IsSimpleRing.instIsSemisimpleRing _

end DartLean
