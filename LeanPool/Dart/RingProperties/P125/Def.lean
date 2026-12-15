/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Jacobson.Ring
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000125 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000125, Jacobson. -/
@[dart_property]
def P125 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsJacobsonRing R)
  (fun φ hjac ↦ (isJacobsonRing_iso φ).mp hjac) -- TODO: needs to be re-named upstream.

section

universe v w


theorem P125.ulift_iff : RingPropertyULifts.{v, w} P125 P125 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hjac⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, (isJacobsonRing_iso ULift.ringEquiv).mp hjac⟩
  · rintro ⟨hcomm, hjac⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, (isJacobsonRing_iso ULift.ringEquiv.symm).mp hjac⟩

end

end DartLean
