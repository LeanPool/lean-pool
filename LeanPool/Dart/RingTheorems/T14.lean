/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.RingProperties.P4.Def

/-! # Database of Ring Theory logic entry 000014 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T14 : P2 R → P4 R := by
  dsimp [P2, P4]
  intro h
  let := h.toDivisionRing
  exact ⟨this.isSimpleRing, inferInstance⟩

end DartLean
