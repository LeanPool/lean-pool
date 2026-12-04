/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Jacobson.Radical

import TauCeti.RingTheory.Jacobson.MulOpposite

/-! # Database of Ring Theory property 000006 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000006` ("semiprimitive", a.k.a. Jacobson semisimple / J-semisimple): the
Jacobson radical is zero. Formalized directly as `Ring.jacobson R = ⊥`, where `Ring.jacobson R`
is Mathlib's Jacobson radical (the intersection of the maximal *left* ideals, packaged as a
two-sided ideal).

Invariance under a ring isomorphism comes from `Ideal.map_jacobson_of_surjective` at `I = ⊥`,
exactly as in `P20`/`P21`/`P24`/`P26`.

**DART marks this `symmetric = true`.** Classically the Jacobson radical built from maximal left
ideals coincides with the one built from maximal right ideals (see `Ring.jacobson`'s own module
docstring in Mathlib, which states this as a fact even though it isn't proved there). Mathlib
itself doesn't have that left/right agreement lemma yet (flagged as a `-- Need left-right
symmetry of Jacobson radical` `proof_wanted` in
    `Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean`),
but TauCeti now proves it: `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`, via the manifestly
self-dual characterization `x ∈ J(R) ↔ ∀ y z, IsUnit (1 + y*x*z)`. -/
@[dart_property]
def P6 : SymmetricRingProperty where
  toPred R := Ring.jacobson R = ⊥
  well_defined {R S} _ _ φ h := by
    have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
      (by simp)
    simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
    rw [← heq, h, Ideal.map_bot]
  symmetric {R} _ h := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ : ∃ x : R, MulOpposite.op x = y := ⟨y.unop, rfl⟩
    have hx : x ∈ Ring.jacobson R := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp hy
    rw [h, Ideal.mem_bot] at hx
    simp [hx]

section

universe v w

private theorem P6.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : Ring.jacobson R = ⊥) : Ring.jacobson S = ⊥ := by
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  rw [← heq, h, Ideal.map_bot]

/-- `P6` ("semiprimitive") is invariant under `ULift`. -/
theorem P6.ulift_iff : RingPropertyULifts.{v, w} P6 P6 := fun {R : Type v} [Ring R] =>
  ⟨P6.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P6.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
