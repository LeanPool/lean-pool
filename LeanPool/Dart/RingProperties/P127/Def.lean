/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000127 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000127, normal domain. -/
@[dart_property]
def P127 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsDomain R ∧ IsIntegrallyClosed R)
  (fun φ ⟨h₁, _⟩ ↦ ⟨φ.isDomain_iff.mp h₁, IsIntegrallyClosed.of_equiv φ⟩)

section

universe v w


/-- Heterogeneous version of `P127`'s `well_defined`, at the `pred`/conjunct level (i.e. once
`R`, `S` are already known `CommRing`s) -- reused by `P126` (Schreier domain), whose own
predicate has `P127 R` as a conjunct. -/
theorem P127_pred_transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : IsDomain R ∧ IsIntegrallyClosed R) : IsDomain S ∧ IsIntegrallyClosed S := by
  have := h.2
  exact ⟨φ.isDomain_iff.mp h.1, IsIntegrallyClosed.of_equiv φ⟩

theorem P127_transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : P127 R) : P127 S := by
  obtain ⟨hcomm, hpred⟩ := h
  exact ⟨φ.toMulEquiv.surjective.isMulCommutative, P127_pred_transfer φ hpred⟩

theorem P127.ulift_iff : RingPropertyULifts.{v, w} P127 P127 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, P127_pred_transfer ULift.ringEquiv hpred⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, P127_pred_transfer ULift.ringEquiv.symm hpred⟩

end

end DartLean
