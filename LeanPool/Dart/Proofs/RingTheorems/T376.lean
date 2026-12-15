/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P49.Def
public import LeanPool.Dart.Proofs.RingProperties.P146.Def
public import LeanPool.Dart.Proofs.RingTheorems.T130
public import LeanPool.Dart.Proofs.RingTheorems.T152
public import LeanPool.Dart.Proofs.RingTheorems.T377

/-! # Database of Ring Theory logic entry 000376 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000376`: "ring is Zorn ===> ring is potent".

Both `P49` ("Zorn") and `P146` ("potent") are `SymmetricRingProperty`s, so no sidedness enters.

Chain: `T130` unfolds Zorn as `P48 R ∧ P22 R` (`I_0`/semipotent plus a nil Jacobson radical);
`T152` upgrades the nil-radical conjunct `P22 R` to lift/rad `P26 R` (idempotents lift along a
nil ideal — the classical "idempotents lift modulo a nil ideal" fact); `T377` then repackages
`P48 R ∧ P26 R` as potent `P146 R`, matching Nicholson's definition of a potent ring. -/
@[dart_ring_theorem]
theorem T376 : P49 R → P146 R := by
  intro h
  obtain ⟨h48, h22⟩ := T130.mp h
  exact T377.mpr ⟨h48, T152 h22⟩

end DartLean
