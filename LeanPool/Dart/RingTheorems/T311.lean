/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P54.Def
public import LeanPool.Dart.RingProperties.P61.Def

/-! # Database of Ring Theory logic entry 000311 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T311 : P61 R → P54 R := by
  dsimp [P61, P54]
  rintro ⟨hfield, _⟩
  exact hfield

end DartLean
