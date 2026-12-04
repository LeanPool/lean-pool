/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P6.Def

/-! # Database of Ring Theory logic entry 000482 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000482`: *"ring is semiprimitive `<==>` has Jacobson radical $\{0\}$."* -/
@[dart_ring_theorem]
theorem T482 : P6 R ↔ Ring.jacobson R = ⊥ := Iff.rfl

end DartLean
