/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Database of Ring Theory property 000055 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000055, algebraically closed field. -/
@[dart_property]
def P55 : SymmetricRingProperty := .ofFieldProperty
  (fun R ↦ IsAlgClosed R)
  (fun φ _ ↦ IsAlgClosed.of_ringEquiv _ _ φ)

section

universe v w

/-- Heterogeneous version of `IsAlgClosed.of_ringEquiv` (that lemma is pinned to a single
ambient universe since it reuses a `variable (k : Type u)` from earlier in its file). Verbatim
copy of its proof. -/
private theorem P55.isAlgClosed_transfer {k : Type*} {k' : Type*} [Field k] [Field k']
    (e : k ≃+* k') [IsAlgClosed k] : IsAlgClosed k' := by
  apply IsAlgClosed.of_exists_root
  intro p hmp hp
  have hpe : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hp)
  rcases IsAlgClosed.exists_root (k := k) (p.map e.symm.toRingHom) hpe with ⟨x, hx⟩
  refine ⟨e x, ?_⟩
  rw [Polynomial.IsRoot] at hx
  apply e.symm.injective
  rw [map_zero, ← hx]
  clear hx hpe hp hmp
  induction p using Polynomial.induction_on <;> simp_all

/-- `P55` (algebraically closed field) is invariant under `ULift`. -/
theorem P55.ulift_iff : RingPropertyULifts.{v, w} P55 P55 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    exact ⟨hfR, P55.isAlgClosed_transfer ULift.ringEquiv⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    exact ⟨hfU, P55.isAlgClosed_transfer ULift.ringEquiv.symm⟩

end

end DartLean
