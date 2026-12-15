/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P116.Def

/-! # Database of Ring Theory logic entry 000281 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T281 : P111 R → P116 R := by
  dsimp [P111, P116]
  rintro ⟨hcomm, hD⟩
  exact ⟨hcomm, inferInstance⟩

end DartLean
