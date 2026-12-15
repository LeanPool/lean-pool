/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P100.Def

/-! # Database of Ring Theory logic entry 000549 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000549`: *"ring is not nonzero socle on the left `===>` has Left socle $\{0\}$."* -/
@[dart_ring_theorem]
theorem T549 : ¬ P100.left R → Ring.socle R = ⊥ :=
  not_not.mp

end DartLean
