/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic

/-! # Database of Ring Theory property 000071 -/

@[expose] public section

namespace DartLean

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- DaRT property 000071, semihereditary. -/
@[dart_property]
def P71 : RingProperty where
  toPred R := ∀ I : Ideal R, I.FG → Module.Projective R I
  well_defined φ h J hJ :=
    have := h _ (Submodule.FG.map φ.symm.toSemilinearEquiv.toLinearMap hJ)
    Module.Projective.of_equiv (φ.symm.toSemilinearEquiv.submoduleMap J).symm

section

universe v w

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The `P71.well_defined` argument, restated heterogeneously. -/
theorem P71.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, I.FG → Module.Projective R I) :
    ∀ I : Ideal S, I.FG → Module.Projective S I := fun J hJ =>
  have := h _ (Submodule.FG.map φ.symm.toSemilinearEquiv.toLinearMap hJ)
  Module.Projective.of_equiv (φ.symm.toSemilinearEquiv.submoduleMap J).symm

/-- `P71` (every f.g. ideal is projective) is invariant under `ULift`. -/
theorem P71.ulift_iff : RingPropertyULifts.{v, w} P71 P71 := fun {R : Type v} [Ring R] => by
  constructor
  · intro h
    have h' : ∀ I : Ideal (ULift.{w} R), I.FG → Module.Projective (ULift.{w} R) I := h
    exact P71.transfer ULift.ringEquiv h'
  · intro h
    have h' : ∀ I : Ideal R, I.FG → Module.Projective R I := h
    exact P71.transfer ULift.ringEquiv.symm h'

end

end DartLean
