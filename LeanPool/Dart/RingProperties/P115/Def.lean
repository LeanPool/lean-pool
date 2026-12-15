/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000115 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000115, regular local. -/
@[dart_property]
def P115 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsRegularLocalRing R)
  (fun {R S} _ _ φ hreg ↦ by
    have := φ.isLocalRing
    have := isNoetherianRing_of_ringEquiv R φ
    constructor
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal φ,
      Ideal.spanFinrank_map_eq_of_ringEquiv φ, hreg.spanFinrank_maximalIdeal,
      RingEquiv.ringKrullDim φ])

section

universe v w

theorem P115.ulift_iff : RingPropertyULifts.{v, w} P115 P115 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, (have := hpred; IsRegularLocalRing.of_ringEquiv ULift.ringEquiv)⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, (have := hpred; IsRegularLocalRing.of_ringEquiv ULift.ringEquiv.symm)⟩

end

end DartLean
