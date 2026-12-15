/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent

/-! # Database of Ring Theory property 000024 -/

@[expose] public section

namespace DartLean

open MulOpposite

/-- DaRT property 000024, semilocal. -/
@[dart_property]
def P24 : SymmetricRingProperty where
  toPred R := IsArtinianRing (R ⧸ Ring.jacobson R)
  well_defined {R S} _ _ φ h := by
    have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
      (by simp)
    simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
    exact (Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm).isArtinianRing
  symmetric {R} _ h := by
    -- `R ⧸ J(R)` is semiprimitive, so being Artinian makes it semisimple.
    have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
    have hsurj : Function.Surjective (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))) := by
      intro y
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (unop y)
      exact ⟨op r, by simp [hr]⟩
    have hq : IsArtinianRing
        (Rᵐᵒᵖ ⧸ RingHom.ker (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R)))) :=
      (RingHom.quotientKerEquivOfSurjective hsurj).symm.isArtinianRing
    exact (Ideal.quotEquivOfEq (ker_op_quotient_mk R)).isArtinianRing

section

universe v w

private theorem P24.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsArtinianRing (R ⧸ Ring.jacobson R)) : IsArtinianRing (S ⧸ Ring.jacobson S) := by
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : R →+* S)) φ.surjective (I := ⊥)
    (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  exact (Ideal.quotientEquiv (Ring.jacobson R) (Ring.jacobson S) φ heq.symm).isArtinianRing

/-- `P24` is invariant under `ULift`. -/
theorem P24.ulift_iff : RingPropertyULifts.{v, w} P24 P24 := fun {R : Type v} [Ring R] =>
  ⟨P24.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P24.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
