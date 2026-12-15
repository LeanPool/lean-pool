/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.Radicals.LocalRingBasic

/-! # Database of Ring Theory logic entry 000280 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000280`: a ring is a division ring iff it is local and semiprimitive
(`P2 ↔ P23 ∧ P6`).

"Semiprimitive" is expressed as `Ring.jacobson R = ⊥`, and the commutative analogue
`IsLocalRing.isField_iff_maximalIdeal_eq` does not cover the noncommutative division-ring case,
so both directions are proved directly.

* (⟹) `IsDivisionRing.toDivisionRing` supplies a `DivisionRing R` structure on the ambient ring.
  Locality then follows from `IsLocalRing.of_isUnit_or_isUnit_one_sub_self` (one of `a`, `1 - a`
  is nonzero, hence a unit), and `J(R) = ⊥` from `IsSemisimpleModule.jacobson_eq_bot` — a
  division ring is semisimple as a module over itself.
* (←) Mathlib's noncommutative `IsLocalRing` API has no `maximalIdeal` (that is `CommSemiring`
  only), so the key fact "in a local ring the nonunits are exactly `J(R)`" comes from
  `DartLean/Slop/Radicals/LocalRingBasic.lean` (`IsLocalRing.mem_jacobson_of_not_isUnit`): a local
    ring is
  Dedekind-finite (a one-sided inverse is two-sided), because its idempotents are trivial;
  therefore `y * x * z` a unit forces `x` a unit, and the symmetric characterization
  `mem_jacobson_iff_isUnit` puts every nonunit into `J(R)`. With `J(R) = ⊥` this says every
  nonzero element is a unit, and `IsLocalRing` supplies `Nontrivial R`. -/
@[dart_ring_theorem]
theorem T280 : P2 R ↔ P23 R ∧ P6 R := by
  dsimp [P2, P23, P6]
  constructor
  · intro h
    classical
    let _ := h.toDivisionRing
    exact ⟨IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
        if ha : a = 0 then Or.inr (by rw [ha, sub_zero]; exact isUnit_one)
        else Or.inl (isUnit_iff_ne_zero.mpr ha),
      IsSemisimpleModule.jacobson_eq_bot R R⟩
  · rintro ⟨hloc, hj⟩
    have : IsLocalRing R := hloc
    refine ⟨inferInstance, fun a ha => ?_⟩
    by_contra hu
    have hmem := IsLocalRing.mem_jacobson_of_not_isUnit hu
    rw [hj, Ideal.mem_bot] at hmem
    exact ha hmem

end DartLean
