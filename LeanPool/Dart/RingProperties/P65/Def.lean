/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Database of Ring Theory property 000065 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000065, principal ideal domain. -/
@[dart_property]
def P65 : RingProperty where
  toPred R := IsDomain R ∧ IsPrincipalIdealRing R
  well_defined φ h := by
    obtain ⟨h1, h2⟩ := h
    exact ⟨φ.isDomain_iff.mp h1, IsPrincipalIdealRing.of_surjective φ.toRingHom φ.surjective⟩

section

universe v w

/-- `P65` (PID domain) is invariant under `ULift`. -/
theorem P65.ulift_iff : RingPropertyULifts.{v, w} P65 P65 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨ULift.ringEquiv.isDomain_iff.mp h1,
      IsPrincipalIdealRing.of_surjective ULift.ringEquiv.toRingHom ULift.ringEquiv.surjective⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ULift.ringEquiv.isDomain_iff.mpr h1,
      IsPrincipalIdealRing.of_surjective ULift.ringEquiv.symm.toRingHom
        ULift.ringEquiv.symm.surjective⟩

end

end DartLean
