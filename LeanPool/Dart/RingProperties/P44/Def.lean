/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-! # Database of Ring Theory property 000044 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000044, IBN. -/
@[dart_property]
def P44 : SymmetricRingProperty where
  toPred R := InvariantBasisNumber R
  -- TODO: We should have this upstream.
  well_defined {R S} _ _ φ h := by
    refine ⟨fun {n m} a => ?_⟩
    -- View `S` (hence `Fin n → S`) as an `R`-module by pulling its own `S`-module structure back
    -- along `φ : R →+* S`; conjugating `a` with the resulting φ-twisted pointwise equivalences
    -- `Fin n → R ≃ₗ[R] Fin n → S` turns `a` into an `R`-linear equivalence, to which `h` applies.
    let : Module R S := Module.compHom S φ.toRingHom
    let en : (Fin n → R) ≃ₗ[R] Fin n → S :=
      LinearEquiv.piCongrRight fun _ => Module.compHom.toLinearEquiv φ
    let em : (Fin m → R) ≃ₗ[R] Fin m → S :=
      LinearEquiv.piCongrRight fun _ => Module.compHom.toLinearEquiv φ
    let aR : (Fin n → S) ≃ₗ[R] Fin m → S := { a with map_smul' := fun r x => a.map_smul (φ r) x }
    exact (invariantBasisNumber_iff R).mp h (en.trans (aR.trans em.symm))
  symmetric {R} _ h := MulOpposite.invariantBasisNumber_iff.mpr h

section

universe v w

theorem P44.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : InvariantBasisNumber R) : InvariantBasisNumber S := by
  refine ⟨fun {n m} a => ?_⟩
  let : Module R S := Module.compHom S φ.toRingHom
  let en : (Fin n → R) ≃ₗ[R] Fin n → S :=
    LinearEquiv.piCongrRight fun _ => Module.compHom.toLinearEquiv φ
  let em : (Fin m → R) ≃ₗ[R] Fin m → S :=
    LinearEquiv.piCongrRight fun _ => Module.compHom.toLinearEquiv φ
  let aR : (Fin n → S) ≃ₗ[R] Fin m → S := { a with map_smul' := fun r x => a.map_smul (φ r) x }
  exact (invariantBasisNumber_iff R).mp h (en.trans (aR.trans em.symm))

/-- `P44` ("invariant basis number") is invariant under `ULift`. -/
theorem P44.ulift_iff : RingPropertyULifts.{v, w} P44 P44 := fun {R : Type v} [Ring R] =>
  ⟨P44.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P44.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
