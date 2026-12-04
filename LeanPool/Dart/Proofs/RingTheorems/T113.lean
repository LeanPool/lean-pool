/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P85.Def
public import LeanPool.Dart.RingProperties.P42.Def
public import LeanPool.Dart.Proofs.Regular.StablyFinite

/-! # Database of Ring Theory logic entry 000113 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Left-handed core of DART `LOG_000113`: a ring of finite **left** uniform dimension is stably
finite.

`P85.left R` is definitionally `HasFiniteUniformDimension R R`, so this is
`StablyFinite.isStablyFiniteRing_of_hasFiniteUniformDimension`
    (`DartLean/Slop/Regular/StablyFinite.lean`): `Rⁿ` again
has finite uniform dimension by additivity over finite direct sums
(`hasFiniteUniformDimension_pi_fin`), a module of finite uniform dimension has a Dedekind-finite
endomorphism ring (`StablyFinite.isDedekindFiniteMonoid_moduleEnd`, Lam, *Lectures on Modules and
    Rings*,
§6C), and `Mₙ(R)` is Dedekind finite iff `End_R(Rⁿ)` is. -/
theorem T113_core (h : P85.left R) : P42 R :=
  StablyFinite.isStablyFiniteRing_of_hasFiniteUniformDimension h

/-- DART `LOG_000113` (`variety = 0`, `active = true`):
*"ring is finite uniform dimension on the left or right `===>` ring is stably finite"*.

DART gives `PROP_000085` ("finite uniform dimension") side code `4`, i.e. the *disjunction* of
the two one-sided readings, so the hypothesis is spelled `P85.left R ∨ P85.right R` (cf. `T240`).
`PROP_000042` ("stably finite") has side code `0` and is symmetric.

The right-hand case reduces to the left-hand one: `P85.right R` is by definition
`P85.left Rᵐᵒᵖ`, and `P42` is a `SymmetricRingProperty`, so `T113_core` at `Rᵐᵒᵖ` transports
back along `SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T113 : P85.left R ∨ P85.right R → P42 R := by
  rintro (h | h)
  · exact T113_core h
  · exact (P42.symmetric_iff R).mpr (T113_core (R := Rᵐᵒᵖ) h)

end DartLean
