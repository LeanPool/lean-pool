/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P67.Def

/-! # Database of Ring Theory property 000068 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000068, Bezout domain. -/
@[dart_property]
def P68 : RingProperty where
  toPred R := IsDomain R ∧ IsBezout R
  well_defined φ h := by
    obtain ⟨h1, h2⟩ := h
    exact ⟨φ.isDomain_iff.mp h1, IsBezout.of_bijective φ.toRingHom φ.bijective⟩

section

universe v w

/-- `P68` (Bezout domain) is invariant under `ULift`. -/
theorem P68.ulift_iff : RingPropertyULifts.{v, w} P68 P68 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    have hbij : Function.Bijective (ULift.ringEquiv.toRingHom : ULift.{w} R →+* R) :=
      ULift.ringEquiv.bijective
    exact ⟨ULift.ringEquiv.isDomain_iff.mp h1, IsBezout.of_bijective ULift.ringEquiv.toRingHom hbij⟩
  · rintro ⟨h1, h2⟩
    have hbij : Function.Bijective (ULift.ringEquiv.symm.toRingHom : R →+* ULift.{w} R) :=
      ULift.ringEquiv.symm.bijective
    exact ⟨ULift.ringEquiv.isDomain_iff.mpr h1,
      IsBezout.of_bijective ULift.ringEquiv.symm.toRingHom hbij⟩

end

end DartLean
