/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Defs

/-! # Database of Ring Theory property 000070 -/

@[expose] public section

namespace DartLean

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- DaRT property 000070, hereditary. -/
@[dart_property]
def P70 : RingProperty where
  toPred R := ∀ I : Ideal R, Module.Projective R I
  well_defined φ _ J :=
    Module.Projective.of_equiv (φ.symm.toSemilinearEquiv.submoduleMap J).symm

section

universe v w

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The `P70.well_defined` argument, restated heterogeneously. -/
theorem P70.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, Module.Projective R I) :
    ∀ I : Ideal S, Module.Projective S I := fun J =>
  Module.Projective.of_equiv (φ.symm.toSemilinearEquiv.submoduleMap J).symm

/-- `P70` (every ideal is projective) is invariant under `ULift`. -/
theorem P70.ulift_iff : RingPropertyULifts.{v, w} P70 P70 := fun {R : Type v} [Ring R] => by
  constructor
  · intro h
    have h' : ∀ I : Ideal (ULift.{w} R), Module.Projective (ULift.{w} R) I := h
    exact P70.transfer ULift.ringEquiv h'
  · intro h
    have h' : ∀ I : Ideal R, Module.Projective R I := h
    exact P70.transfer ULift.ringEquiv.symm h'

end

end DartLean
