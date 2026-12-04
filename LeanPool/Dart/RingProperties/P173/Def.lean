/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Database of Ring Theory property 000173 -/

@[expose] public section

namespace DartLean

/-- DART records this property as commutative-only, so it's only defined for CommRings here. -/
@[dart_property]
def P173 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ PreValuationRing R)
  (fun φ hval ↦ by
    -- TODO: this should be an instance upstream?
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨c, hc | hc⟩ := hval.cond (φ.symm x) (φ.symm y)
    · exact ⟨φ c, .inl (by simpa using congrArg φ hc)⟩
    · exact ⟨φ c, .inr (by simpa using congrArg φ hc)⟩)

section

universe v w

/-- Heterogeneous transfer of `P173`'s predicate (`PreValuationRing`) along a ring isomorphism
of commutative rings. -/
theorem P173.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (hval : PreValuationRing R) : PreValuationRing S := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨c, hc | hc⟩ := hval.cond (φ.symm x) (φ.symm y)
  · exact ⟨φ c, .inl (by simpa using congrArg φ hc)⟩
  · exact ⟨φ c, .inr (by simpa using congrArg φ hc)⟩

/-- `P173` is invariant under `ULift`. -/
theorem P173.ulift_iff : RingPropertyULifts.{v, w} P173 P173 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P173.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P173.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
