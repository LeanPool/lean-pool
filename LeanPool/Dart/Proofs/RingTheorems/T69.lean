/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P75.Def

/-! # Database of Ring Theory logic entry 000069 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of `LOG_000069`: a left V ring is semiprimitive.

`P75.left R` says every left `R`-module `M` has `sInf {N : Submodule R M | IsCoatom N} = ⊥`,
i.e. `Module.jacobson R M = ⊥`. Instantiating at `M := R` gives `Module.jacobson R R = ⊥`, and
`Ring.jacobson R` is by definition (`abbrev`) `Module.jacobson R R`, so this is literally
`P6 R`. -/
theorem T69_of_left : P75.left R → P6 R := by
  dsimp [P75, P6]
  intro h
  exact h R

/-- DART `LOG_000069`: "ring is V ring on the left or right ⟹ ring is semiprimitive".

The hypothesis is DART's side code 4 ("on the left or right"), i.e. a genuine *disjunction*
`P75.left R ∨ P75.right R`, not the left-and-right conjunction.

The left disjunct is `T69_of_left`. For the right disjunct, `P75.right R` is by definition
`P75.left Rᵐᵒᵖ`, so `T69_of_left` applied at `Rᵐᵒᵖ` yields `P6 Rᵐᵒᵖ`; since `P6`
(semiprimitive) is a `SymmetricRingProperty`, `SymmetricRingProperty.symmetric_iff` transports
that back to `P6 R`. (This repo proves the left/right agreement of the Jacobson radical in
`DartLean.RingProperties.P24.Def`, which is what makes `P6.symmetric` available.)

The implication holds for arbitrary rings. -/
@[dart_ring_theorem]
theorem T69 : (P75.left R ∨ P75.right R) → P6 R := by
  rintro (h | h)
  · exact T69_of_left h
  · exact (P6.symmetric_iff R).mpr (T69_of_left (R := Rᵐᵒᵖ) h)

end DartLean
