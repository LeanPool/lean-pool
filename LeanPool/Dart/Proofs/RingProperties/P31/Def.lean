/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import Mathlib.RingTheory.Jacobson.Radical
public import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent

/-! # Database of Ring Theory property 000031 -/

@[expose] public section

namespace DartLean

open MulOpposite

/-- Von Neumann regularity (`P14`'s predicate `∀ x, ∃ y, x = x * y * x`) transports along a
ring isomorphism. Factored out because `P31` needs it twice: once for `well_defined` and once
inside `symmetric`, where the quotient by the Jacobson radical of `Rᵐᵒᵖ` has to be identified
with the opposite of the quotient of `R`. -/
theorem vnr_of_ringEquiv {A B : Type u} [Ring A] [Ring B] (φ : A ≃+* B)
    (h : ∀ x : A, ∃ y : A, x = x * y * x) : ∀ x : B, ∃ y : B, x = x * y * x :=
  P14.well_defined φ h

/-- DART's "top regular" (`PROP_000031`): the quotient `R ⧸ J(R)` by the Jacobson radical is
von Neumann regular.

Stated for general (not necessarily commutative) rings, using the two-sided-ideal quotient
`R ⧸ Ring.jacobson R`, with von Neumann regularity spelled out exactly as in `P14`
(`∀ x, ∃ y, x = x * y * x`).

DART marks `PROP_000031` `symmetric: true`, and this is a `SymmetricRingProperty` with a real
proof. Von Neumann regularity is manifestly two-sided (the defining formula is palindromic —
see `P14.symmetric`), so the only real content is identifying `Rᵐᵒᵖ ⧸ J(Rᵐᵒᵖ)` with
`(R ⧸ J(R))ᵐᵒᵖ`. That needs the left-right symmetry of the Jacobson radical, which Mathlib
lacks; it is proved as `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff` and `ker_op_quotient_mk` in
`DartLean/Slop/Radicals/JacobsonIdempotent.lean`, and reused here verbatim (same shape as
`P29`'s "top
simple"). -/
@[dart_property]
def P31 : SymmetricRingProperty where
  toPred R := ∀ x : R ⧸ Ring.jacobson R, ∃ y : R ⧸ Ring.jacobson R, x = x * y * x
  well_defined {R S} _ _ φ h := by
    have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
      (by simp)
    simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
    exact vnr_of_ringEquiv
      (Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm) h
  symmetric {R} _ h := by
    -- Von Neumann regularity of `R ⧸ J(R)` passes to its opposite ring (palindromic formula).
    have hop : ∀ x : (R ⧸ Ring.jacobson R)ᵐᵒᵖ, ∃ y : (R ⧸ Ring.jacobson R)ᵐᵒᵖ, x = x * y * x :=
      P14.symmetric h
    have hsurj : Function.Surjective (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))) := by
      intro y
      obtain ⟨q, rfl⟩ : ∃ q, op q = y := ⟨unop y, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨op r, rfl⟩
    -- `Rᵐᵒᵖ ⧸ ker(Rᵐᵒᵖ → (R ⧸ J(R))ᵐᵒᵖ) ≃+* (R ⧸ J(R))ᵐᵒᵖ`, and that kernel is `J(Rᵐᵒᵖ)`.
    have hq := vnr_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj).symm hop
    exact vnr_of_ringEquiv (Ideal.quotEquivOfEq (ker_op_quotient_mk R)) hq

section

universe v w

private theorem P31.vnr_of_ringEquiv' {A B : Type*} [Ring A] [Ring B] (φ : A ≃+* B)
    (h : ∀ x : A, ∃ y : A, x = x * y * x) : ∀ x : B, ∃ y : B, x = x * y * x := fun z => by
  obtain ⟨y, hy⟩ := h (φ.symm z)
  exact ⟨φ y, by simpa using congrArg φ hy⟩

private theorem P31.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ x : R ⧸ Ring.jacobson R, ∃ y : R ⧸ Ring.jacobson R, x = x * y * x) :
    ∀ x : S ⧸ Ring.jacobson S, ∃ y : S ⧸ Ring.jacobson S, x = x * y * x := by
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  exact P31.vnr_of_ringEquiv'
    (Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm) h

/-- `P31` ("top regular") is invariant under `ULift`. -/
theorem P31.ulift_iff : RingPropertyULifts.{v, w} P31 P31 := fun {R : Type v} [Ring R] =>
  ⟨P31.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P31.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
