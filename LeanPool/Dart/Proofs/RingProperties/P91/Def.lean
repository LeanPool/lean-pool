/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000091 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000091` ("dual ring"): for every right ideal `B`, `r.ann (l.ann B) = B`.

Formalized on the left, per this project's convention of applying Mathlib's own default side:
`Ideal R = Submodule R R` is the lattice of **left** ideals for a noncommutative `R`, so the
statement here is the mirror image `l.ann (r.ann B) = B` for every left ideal `B`, where
`r.ann B = {y | ∀ b ∈ B, b * y = 0}` and `l.ann A = {x | ∀ y ∈ A, x * y = 0}`. The two
annihilators are spelled out as sets rather than through `Submodule.annihilator`, which only
covers the left-module (left-annihilator) direction and would need `Rᵐᵒᵖ` gymnastics for the
other one.

The inclusion `B ⊆ l.ann (r.ann B)` holds in every ring; the content of the property is the
reverse inclusion. DART records this property as `symmetric: false`, so `.left`/`.right` are
tracked separately. -/
@[dart_property]
def P91 : RingProperty where
  toPred R := ∀ B : Ideal R,
    {x : R | ∀ y : R, (∀ b ∈ B, b * y = 0) → x * y = 0} = (B : Set R)
  well_defined {R S} _ _ φ h := by
    intro B
    have hA := h (B.comap (φ : R →+* S))
    ext s
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · intro hs
      have hmem : φ.symm s ∈ B.comap (φ : R →+* S) := by
        rw [← SetLike.mem_coe, ← hA]
        intro y hy
        -- `hy` says `y` right-annihilates `comap φ B`; transport it to `φ y` and `B`
        have hy' : ∀ b ∈ B, b * φ y = 0 := by
          intro b hb
          have hb' : φ.symm b ∈ B.comap (φ : R →+* S) := by
            rw [Ideal.mem_comap]
            simpa using hb
          have := congrArg φ (hy _ hb')
          simpa using this
        have := hs _ hy'
        have := congrArg φ.symm this
        simpa using this
      rw [Ideal.mem_comap] at hmem
      simpa using hmem
    · intro hs y hy
      exact hy s hs

section

universe v w

/-- Heterogeneous version of `P91.well_defined`: same proof, but `R` and `S` are allowed to live
in different universes (needed to transfer along `ULift.ringEquiv`, which `P91.well_defined`
itself cannot consume since it is pinned to a single universe). -/
theorem P91_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P91 : RingProperty).left R) : (P91 : RingProperty).left S := by
  intro B
  have hA := h (B.comap (φ : R →+* S))
  ext s
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hs
    have hmem : φ.symm s ∈ B.comap (φ : R →+* S) := by
      rw [← SetLike.mem_coe, ← hA]
      intro y hy
      have hy' : ∀ b ∈ B, b * φ y = 0 := by
        intro b hb
        have hb' : φ.symm b ∈ B.comap (φ : R →+* S) := by
          rw [Ideal.mem_comap]
          simpa using hb
        have := congrArg φ (hy _ hb')
        simpa using this
      have := hs _ hy'
      have := congrArg φ.symm this
      simpa using this
    rw [Ideal.mem_comap] at hmem
    simpa using hmem
  · intro hs y hy
    exact hy s hs

/-- `P91` ("dual ring") is invariant under `ULift`. -/
theorem P91.ulift_iff : RingPropertyULifts.{v, w} P91 P91 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P91_transfer ULift.ringEquiv h, fun h => P91_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
