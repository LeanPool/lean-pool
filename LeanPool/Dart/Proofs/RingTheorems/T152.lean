/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P22.Def
public import LeanPool.Dart.Proofs.RingProperties.P26.Def

import Mathlib.RingTheory.Idempotents

/-! # Database of Ring Theory logic entry 000152 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000152`: "ring is nil radical ===> ring is lift/rad".

If the Jacobson radical `J(R)` is nil (`P22`: every element of `Ring.jacobson R` is nilpotent),
then idempotents lift modulo `J(R)` (`P26`).

This is the classical "idempotents lift along nil ideals" fact, and it needs only *nil* — not
nilpotent — so DART's hypothesis is exactly right, no extra hypothesis required. Mathlib has it
for an arbitrary (possibly noncommutative) ring as
`exists_isIdempotentElem_eq_of_ker_isNilpotent`, stated for a ring hom `f` whose kernel is
elementwise nilpotent; here `f = Ideal.Quotient.mk (Ring.jacobson R)`, whose kernel is
`Ring.jacobson R` (`Ideal.mk_ker`) and which is surjective, so every idempotent of the quotient is
in its range. -/
@[dart_ring_theorem]
theorem T152 : P22 R → P26 R := by
  dsimp [P22, P26]
  intro h e' he'
  exact exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk (Ring.jacobson R))
    (fun x hx ↦ h x (by rwa [Ideal.mk_ker] at hx)) e'
    (Ideal.Quotient.mk_surjective e') he'

end DartLean
