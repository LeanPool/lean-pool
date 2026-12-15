/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P173.Def

/-! # Database of Ring Theory property 000172 -/

@[expose] public section

namespace DartLean

/-- `PROP_000172`, "valuation ring" (i.e. "valuation domain"): restated as `PROP_000173`
(`P173`, plain valuation ring, no domain requirement) conjoined with `IsDomain`. Mathlib's
`ValuationRing` is `PreValuationRing` plus `[CommRing] [IsDomain]` in scope with no extra
data (`class ValuationRing (A) [CommRing A] [IsDomain A] : Prop extends PreValuationRing A`),
so this carries the same content as the old direct `ValuationRing R` formulation. -/
-- TODO Should this be ValuationRing instead though?
@[dart_property]
def P172 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ P173 R ∧ IsDomain R)
  -- TODO?
  (fun φ ⟨h1, h2⟩ ↦ ⟨P173.well_defined φ h1, φ.isDomain_iff.mp h2⟩)

section

universe v w

/-- `P172` is invariant under `ULift`. -/
theorem P172.ulift_iff : RingPropertyULifts.{v, w} P172 P172 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp173, hdom⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P173.ulift_iff.mp hp173, ULift.ringEquiv.isDomain_iff.mp hdom⟩
  · rintro ⟨hc, hp173, hdom⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P173.ulift_iff.mpr hp173, ULift.ringEquiv.symm.isDomain_iff.mp hdom⟩

end

end DartLean
