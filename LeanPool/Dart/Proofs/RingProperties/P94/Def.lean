/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.GroupTheory.OreLocalization.OreSet

/-! # Database of Ring Theory property 000094 -/

@[expose] public section

namespace DartLean

/-- `OreSet` carries data (`oreNum`/`oreDenom` are functions, not just existence statements), so
the DART property "is an Ore ring" is phrased as `Nonempty (OreSet ...)`: an Ore structure merely
has to *exist*, which is the propositional content DART records. -/
@[dart_property]
def P94 : RingProperty where
  toPred R := Nonempty (OreLocalization.OreSet (nonZeroDivisors R))
  well_defined {R S} _ _ φ h := by
    obtain ⟨inst⟩ := h
    have memS : ∀ r ∈ nonZeroDivisors R, φ r ∈ nonZeroDivisors S := fun r hr => by
      rw [← MulEquivClass.map_nonZeroDivisors φ]; exact ⟨r, hr, rfl⟩
    have memR : ∀ s ∈ nonZeroDivisors S, φ.symm s ∈ nonZeroDivisors R := fun s hs => by
      rw [← MulEquivClass.map_nonZeroDivisors φ.symm]; exact ⟨s, hs, rfl⟩
    let toR : ↥(nonZeroDivisors S) → ↥(nonZeroDivisors R) := fun u => ⟨φ.symm u, memR u u.property⟩
    have toR_coe : ∀ u : ↥(nonZeroDivisors S), (toR u : R) = φ.symm u := fun _ => rfl
    refine ⟨⟨?_, fun t u => φ (inst.oreNum (φ.symm t) (toR u)),
      fun t u => ⟨φ (inst.oreDenom (φ.symm t) (toR u)), memS _ (inst.oreDenom _ _).property⟩, ?_⟩⟩
    · intro t1 t2 u ht
      have ht' : φ.symm t1 * (toR u : R) = φ.symm t2 * (toR u : R) := by
        rw [toR_coe]
        apply φ.injective
        simpa using ht
      obtain ⟨s', hs'⟩ := inst.ore_right_cancel (φ.symm t1) (φ.symm t2) (toR u) ht'
      refine ⟨⟨φ s', memS s' s'.property⟩, ?_⟩
      have := congrArg φ hs'
      simpa using this
    · intro t u
      have := congrArg φ (inst.ore_eq (φ.symm t) (toR u))
      simpa [toR_coe] using this

section

universe v w

theorem P94_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P94 : RingProperty).left R) : (P94 : RingProperty).left S := by
  obtain ⟨inst⟩ := h
  have memS : ∀ r ∈ nonZeroDivisors R, φ r ∈ nonZeroDivisors S := fun r hr => by
    rw [← MulEquivClass.map_nonZeroDivisors φ]; exact ⟨r, hr, rfl⟩
  have memR : ∀ s ∈ nonZeroDivisors S, φ.symm s ∈ nonZeroDivisors R := fun s hs => by
    rw [← MulEquivClass.map_nonZeroDivisors φ.symm]; exact ⟨s, hs, rfl⟩
  let toR : ↥(nonZeroDivisors S) → ↥(nonZeroDivisors R) := fun u => ⟨φ.symm u, memR u u.property⟩
  have toR_coe : ∀ u : ↥(nonZeroDivisors S), (toR u : R) = φ.symm u := fun _ => rfl
  refine ⟨⟨?_, fun t u => φ (inst.oreNum (φ.symm t) (toR u)),
    fun t u => ⟨φ (inst.oreDenom (φ.symm t) (toR u)), memS _ (inst.oreDenom _ _).property⟩, ?_⟩⟩
  · intro t1 t2 u ht
    have ht' : φ.symm t1 * (toR u : R) = φ.symm t2 * (toR u : R) := by
      rw [toR_coe]
      apply φ.injective
      simpa using ht
    obtain ⟨s', hs'⟩ := inst.ore_right_cancel (φ.symm t1) (φ.symm t2) (toR u) ht'
    refine ⟨⟨φ s', memS s' s'.property⟩, ?_⟩
    have := congrArg φ hs'
    simpa using this
  · intro t u
    have := congrArg φ (inst.ore_eq (φ.symm t) (toR u))
    simpa [toR_coe] using this

/-- `P94` ("Ore ring") is invariant under `ULift`. -/
theorem P94.ulift_iff : RingPropertyULifts.{v, w} P94 P94 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P94_transfer ULift.ringEquiv h, fun h => P94_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
