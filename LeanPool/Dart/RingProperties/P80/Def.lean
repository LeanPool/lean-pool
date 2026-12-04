/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Module.Injective

/-! # Database of Ring Theory property 000080 -/

@[expose] public section

universe u

namespace DartLean

/-- DaRT property 000080, self-injective. -/
@[dart_property]
def P80 : RingProperty where
  toPred (R : Type u) [Ring R] := Module.Injective R R
  well_defined φ _ := Module.Injective.of_ringEquiv φ φ.toSemilinearEquiv

section

universe v w

/-- `P80` (self-injective) is invariant under `ULift`. -/
theorem P80.ulift_iff : RingPropertyULifts.{v, w} P80 P80 := fun {R : Type v} [Ring R] => by
  set φ : ULift.{w} R ≃+* R := ULift.ringEquiv with hφ
  constructor
  · intro h
    have h' : Module.Injective (ULift.{w} R) (ULift.{w} R) := h
    exact Module.Injective.of_ringEquiv φ φ.toSemilinearEquiv
  · intro h
    have h' : Module.Injective R R := h
    exact Module.Injective.of_ringEquiv φ.symm φ.symm.toSemilinearEquiv

end

end DartLean
