/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P21.Def

/-! # Database of Ring Theory logic entry 000028 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000028`: "ring is semiprimitive ===> ring is nilpotent radical".

`P6 R` unfolds to `Ring.jacobson R = ⊥` and `P21 R` to `IsNilpotent (Ring.jacobson R)`, so this
is immediate: the zero ideal is nilpotent of index 1. -/
@[dart_ring_theorem]
theorem T28 : P6 R → P21 R := by
  dsimp [P6, P21]
  intro h
  exact ⟨1, by rw [Submodule.pow_one, h, Submodule.zero_eq_bot]⟩

end DartLean
