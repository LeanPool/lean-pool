/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000084 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000084, duo. -/
@[dart_property]
def P84 : RingProperty where
  toPred R := ∀ I : Ideal R, I.IsTwoSided
  well_defined {R S} _ _ φ h J := by
    -- TODO Mathlib.RingTheory.Ideal.Maps `Ideal.instIsTwoSidedComap` requires
    -- RingHomClass.toRingHom
    -- in the instance type so we can't just use φ.toRingHom or φ below. Should this be corrected?
    -- Ideal.instIsTwoSidedMapRingHomOfRingHomSurjective is on a plain ring hom (from
    -- RingHomSurjective)
    rw [← Ideal.map_comap_of_surjective (φ : R →+* S) φ.surjective J]
    infer_instance

section

universe v w

/-- The `P84.well_defined` argument, restated heterogeneously (verbatim copy). -/
theorem P84.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, I.IsTwoSided) : ∀ I : Ideal S, I.IsTwoSided := fun J => by
  rw [← Ideal.map_comap_of_surjective (φ : R →+* S) φ.surjective J]
  infer_instance

/-- `P84` (every ideal is two-sided) is invariant under `ULift`. -/
theorem P84.ulift_iff : RingPropertyULifts.{v, w} P84 P84 := fun {R : Type v} [Ring R] =>
  ⟨P84.transfer ULift.ringEquiv, P84.transfer ULift.ringEquiv.symm⟩

end

end DartLean
