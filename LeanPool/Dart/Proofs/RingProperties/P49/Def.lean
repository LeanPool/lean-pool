/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P48.Def

import TauCeti.RingTheory.Jacobson.MulOpposite
import LeanPool.Dart.Proofs.RingProperties.P146.Def

/-! # Database of Ring Theory property 000049 -/

@[expose] public section

namespace DartLean

open MulOpposite

/-- DART `PROP_000049` ("Zorn"): `R` is `I_0` (semipotent, `PROP_000048` = `P48`) and `J(R)` is a
nil ideal.

"Nil ideal" is spelled out elementwise as `∀ x ∈ Ring.jacobson R, IsNilpotent x`; `Ring.jacobson R`
is Mathlib's Jacobson radical.

**DART marks this `symmetric = true`**, and the `symmetric` field is a real proof: the `I_0`
half is `P48.symmetric`, and the nil half uses the left/right symmetry of the Jacobson radical
(`TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`) together with the fact
that `x ^ n = 0` iff `op x ^ n = 0`. -/
@[dart_property]
def P49 : SymmetricRingProperty where
  toPred R := P48 R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x
  well_defined {R S} _ _ φ h := by
    refine ⟨P48.well_defined φ h.1, ?_⟩
    intro y hy
    have hy' : φ.symm y ∈ Ring.jacobson R := P48.mem_jacobson_map φ.symm hy
    obtain ⟨n, hn⟩ := h.2 _ hy'
    refine ⟨n, ?_⟩
    have : φ (φ.symm y ^ n) = φ 0 := by rw [hn]
    rw [map_pow, RingEquiv.apply_symm_apply, map_zero] at this
    exact this
  symmetric {R} _ h := by
    refine ⟨P48.symmetric h.1, ?_⟩
    intro y hy
    have hy' : unop y ∈ Ring.jacobson R :=
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by rwa [op_unop])
    obtain ⟨n, hn⟩ := h.2 _ hy'
    refine ⟨n, ?_⟩
    rw [← op_unop y, ← op_pow, hn, op_zero]

section

universe v w

/-- The `P49.well_defined` argument, restated heterogeneously so it can be applied with
`φ := ULift.ringEquiv` or its `.symm`. -/
theorem P49.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : P48 R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x) :
    P48 S ∧ ∀ x ∈ Ring.jacobson S, IsNilpotent x := by
  refine ⟨DartLean.P48.of_ringEquiv φ h.1, ?_⟩
  intro y hy
  have hy' : φ.symm y ∈ Ring.jacobson R := P48.mem_jacobson_map' φ.symm hy
  obtain ⟨n, hn⟩ := h.2 _ hy'
  refine ⟨n, ?_⟩
  have : φ (φ.symm y ^ n) = φ 0 := by rw [hn]
  rw [map_pow, RingEquiv.apply_symm_apply, map_zero] at this
  exact this

/-- `P49` (Zorn) is invariant under `ULift`. -/
theorem P49.ulift_iff : RingPropertyULifts.{v, w} P49 P49 := fun {R : Type v} [Ring R] =>
  ⟨P49.transfer ULift.ringEquiv, P49.transfer ULift.ringEquiv.symm⟩

end

end DartLean
