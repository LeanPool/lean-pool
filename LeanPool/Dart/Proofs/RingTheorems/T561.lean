/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P22.Def

/-! # Database of Ring Theory logic entry 000561 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000561`: reduced + nil radical ⟹ semiprimitive.

`P22` gives that every element of `J(R)` is nilpotent, and `P10` (reduced) says the only
nilpotent element is `0`; hence `J(R) = ⊥`, which is `P6`.  No commutativity is required. -/
@[dart_ring_theorem]
theorem T561 : P10 R ∧ P22 R → P6 R := by
  dsimp [P10, P22, P6]
  rintro ⟨hred, hnil⟩
  have := hred
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact (hnil x hx).eq_zero

end DartLean
