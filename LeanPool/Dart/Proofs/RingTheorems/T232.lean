/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P41.Def
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P27.Def
public import LeanPool.Dart.Proofs.Injectivity.UtumiUnitRegular

/-! # Database of Ring Theory logic entry 000232 -/

@[expose] public section

namespace DartLean

variable {R : Type u} [Ring R]

/-- A Dedekind-finite left self-injective ring has unit-regular `R ⧸ J(R)`.

This is `DartLean/Slop/Injectivity/UtumiUnitRegular.lean`. Utumi's theorem (`Z(_R R) = J(R)`,
    already in
`DartLean/Slop/Annihilators/Singular.lean`) makes `R ⧸ J(R)` von Neumann regular, and the *unit*
    refinement is run
there by an essential-complement version of Goodearl 4.1(c)⇒(a). It relies on
`UtumiUnitRegular.exists_linearEquiv_of_isCompl` (internal cancellation). -/
private theorem T232_isUnitRegular_quotient_jacobson (hdf : P41 R) (hinj : P80.left R) :
    IsUnitRegular (R ⧸ Ring.jacobson R) :=
  UtumiUnitRegular.isUnitRegular_quotient_jacobson hinj hdf

/-- The left half of DART `LOG_000232`: a Dedekind-finite **left** self-injective ring has
stable range 1.

The last two steps of the classical chain are now infrastructure in
`DartLean/Slop/Regular/StableRange.lean`: unit-regular rings have stable range 1
(`isStableRange1_of_isUnitRegular`, the Fuchs/Kaplansky normal-form argument), and stable range 1
descends from `R ⧸ J(R)` to `R` because units lift modulo the radical
(`isStableRange1_of_quotient_jacobson`). What is left is
`T232_isUnitRegular_quotient_jacobson`. -/
private theorem T232_of_left (hdf : P41 R) (hinj : P80.left R) : P27 R :=
  isStableRange1_of_quotient_jacobson
    (isStableRange1_of_isUnitRegular (T232_isUnitRegular_quotient_jacobson hdf hinj))

/-- DART `LOG_000232`: *"ring is Dedekind finite AND ring is self-injective on the left or
right ===> ring is stable range 1."*

`P41 R` is `IsDedekindFiniteMonoid R`, `P80.left R` is `Module.Injective R R` (left
self-injectivity) with `P80.right R = P80.left Rᵐᵒᵖ` the right-handed version, and
`P27 R` is `∀ a b x, x * a + b = 1 → ∃ y, IsUnit (a + y * b)` (stable range 1).

DART's hypothesis carries side code 4 on `PROP_000080`, i.e. the *disjunction* "left or
right", so it is formalized as `P80.left R ∨ P80.right R`. The right disjunct is handled by
instantiating the left-handed lemma at `Rᵐᵒᵖ` (`P41` is symmetric) and transporting the
conclusion back along `P27`'s symmetry — that is Vaserstein's left/right symmetry of stable
range, proved in `DartLean/Slop/RingProperties/P27/Def.lean`.

The mathematical content sits in `T232_of_left`, and ultimately in
`UtumiUnitRegular.exists_linearEquiv_of_isCompl` (internal cancellation for a Dedekind-finite
left self-injective ring = Utumi 1965, Theorem 5.6 = Goodearl 9.17), which is proved in
`DartLean/Slop/Injectivity/UtumiUnitRegular.lean` on top of
    `DartLean/Slop/Regular/InternalCancellation.lean`. -/
@[dart_ring_theorem]
theorem T232 : P41 R ∧ (P80.left R ∨ P80.right R) → P27 R := by
  rintro ⟨hdf, h | h⟩
  · exact T232_of_left hdf h
  · exact (SymmetricRingProperty.symmetric_iff R P27).mpr
      (T232_of_left (R := Rᵐᵒᵖ) (P41.symmetric hdf) h)

end DartLean
