/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Database of Ring Theory property 000160 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000160, discrete valuation ring. -/
@[dart_property]
def P160 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∃ _ : IsDomain R, IsDiscreteValuationRing R)
  (fun φ h ↦ by
    obtain ⟨hdom, hdvr⟩ := h
    have hdomS := φ.isDomain_iff.mp hdom
    exact ⟨hdomS, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing φ⟩)

section

universe v w

/-- Heterogeneous transfer of `P160`'s predicate (discrete valuation ring) along a ring
isomorphism of commutative rings. -/
theorem P160.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : ∃ _ : IsDomain R, IsDiscreteValuationRing R) :
    ∃ _ : IsDomain S, IsDiscreteValuationRing S := by
  obtain ⟨hdom, hdvr⟩ := h
  have hdomS := φ.isDomain_iff.mp hdom
  exact ⟨hdomS, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing φ⟩

/-- `P160` is invariant under `ULift`. -/
theorem P160.ulift_iff : RingPropertyULifts.{v, w} P160 P160 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P160.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P160.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
