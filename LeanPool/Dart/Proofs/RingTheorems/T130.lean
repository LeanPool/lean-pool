/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P49.Def
public import LeanPool.Dart.Proofs.RingProperties.P22.Def

/-! # Database of Ring Theory logic entry 000130 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000130`: "ring is Zorn `<==>` ring is `I_0` AND ring is nil radical".

`P49` ("Zorn") is *defined* in this repo as the conjunction of `P48` (`I_0`, semipotent) and the
nil-ness of the Jacobson radical, and `P22` ("nil radical") is exactly that second conjunct, so
the equivalence holds by definition. -/
@[dart_ring_theorem]
theorem T130 : P49 R ↔ P48 R ∧ P22 R := by
  dsimp [P49, P48, P22]
  exact Iff.rfl

end DartLean
