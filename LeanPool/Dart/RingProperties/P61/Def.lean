/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.FieldTheory.Perfect

/-! # Database of Ring Theory property 000061 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000061, perfect field. -/
@[dart_property]
def P61 : SymmetricRingProperty := .ofFieldProperty
  PerfectField
  (fun φ h ↦ by
    -- TODO: Should be upstream
    refine ⟨fun {g} hg => ?_⟩
    have hg' : Irreducible (Polynomial.mapEquiv φ.symm g) :=
      (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.symm).toMulEquiv).mpr hg
    have hsep : (Polynomial.mapEquiv φ.symm g).Separable := h.separable_of_irreducible hg'
    exact (Polynomial.separable_map φ.symm.toRingHom).mp hsep)

section

universe v w

private theorem P61.transfer {R : Type*} {S : Type*} [Field R] [Field S] (φ : R ≃+* S)
    (h : PerfectField R) : PerfectField S := by
  refine ⟨fun {g} hg => ?_⟩
  have hg' : Irreducible (Polynomial.mapEquiv φ.symm g) :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.symm).toMulEquiv).mpr hg
  have hsep : (Polynomial.mapEquiv φ.symm g).Separable := h.separable_of_irreducible hg'
  exact (Polynomial.separable_map φ.symm.toRingHom).mp hsep

/-- `P61` (perfect field) is invariant under `ULift`. -/
theorem P61.ulift_iff : RingPropertyULifts.{v, w} P61 P61 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    exact ⟨hfR, P61.transfer ULift.ringEquiv halg⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    exact ⟨hfU, P61.transfer ULift.ringEquiv.symm halg⟩

end

end DartLean
