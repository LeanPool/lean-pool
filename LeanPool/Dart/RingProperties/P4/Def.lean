/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-! # Database of Ring Theory property 000004 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000004, simple Artinian. -/
@[dart_property]
def P4 : SymmetricRingProperty where
  toPred R := IsSimpleRing R ∧ IsArtinianRing R
  well_defined φ h := by
    obtain ⟨h1, h2⟩ := h
    exact ⟨IsSimpleRing.of_ringEquiv φ h1, RingEquiv.isArtinianRing φ⟩
  symmetric h := by
    obtain ⟨h₁, h₂⟩ := h
    have : IsSemisimpleRing _ := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr h₂
    exact ⟨inferInstance, IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mp inferInstance⟩

section

universe v w

private theorem P4.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsSimpleRing R ∧ IsArtinianRing R) : IsSimpleRing S ∧ IsArtinianRing S := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨IsSimpleRing.of_ringEquiv φ h1, RingEquiv.isArtinianRing φ⟩

/-- `P4` ("simple Artinian ring") is invariant under `ULift`. -/
theorem P4.ulift_iff : RingPropertyULifts.{v, w} P4 P4 := fun {R : Type v} [Ring R] =>
  ⟨P4.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P4.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
