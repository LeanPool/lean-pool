/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000114 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000114, unique factorization domain. -/
@[dart_property]
def P114 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsDomain R ∧ UniqueFactorizationMonoid R)
  (fun φ ⟨hdom, hufm⟩ ↦ ⟨φ.isDomain_iff.mp hdom, φ.toMulEquiv.uniqueFactorizationMonoid hufm⟩)

section

universe v w


theorem P114.ulift_iff : RingPropertyULifts.{v, w} P114 P114 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hdom, hufm⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, ULift.ringEquiv.isDomain_iff.mp hdom,
      ULift.ringEquiv.toMulEquiv.uniqueFactorizationMonoid hufm⟩
  · rintro ⟨hcomm, hdom, hufm⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, ULift.ringEquiv.symm.isDomain_iff.mp hdom,
      ULift.ringEquiv.symm.toMulEquiv.uniqueFactorizationMonoid hufm⟩

end

end DartLean
