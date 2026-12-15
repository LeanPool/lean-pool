/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P175.Def

/-! # Database of Ring Theory logic entry 000542 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000542`: *"ring is ?-ring `===>` ring is arithmetical."*

Both properties carry DART side code `0` and are `SymmetricRingProperty`s built with
`ofCommRingProperty`, so no sidedness is involved.

This is immediate from the way `P175` is set up: DART's definition of a "?-ring" lists
"`R` is arithmetical" as its first clause, and `P175`'s predicate states that clause literally
as `P159 R` (rather than re-inlining the distributive-ideal-lattice condition), so the rule is a
projection out of the conjunction — including the commutativity witness, which is shared. -/
@[dart_ring_theorem]
theorem T542 : P175 R → P159 R := by
  dsimp [P175]
  rintro ⟨_, harith, _, _⟩
  exact harith

end DartLean
