/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000096 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000096` ("quasi-duo"): *maximal right ideals are two-sided*.

Formalized on the left, per this project's convention of applying Mathlib's own default side:
in Mathlib `Ideal R = Submodule R R` is the lattice of **left** ideals of `R` (for a
noncommutative `R`), so the statement here is "every maximal left ideal is two-sided". A left
ideal already absorbs multiplication on the left, so being two-sided is exactly the extra
condition `∀ x ∈ I, ∀ r, x * r ∈ I`.

DART records this property as `symmetric: false`, so `.left`/`.right` are tracked separately. -/
@[dart_property]
def P96 : RingProperty where
  toPred R := ∀ I : Ideal R, I.IsMaximal → ∀ x ∈ I, ∀ r : R, x * r ∈ I
  well_defined {R S} _ _ φ h := by
    intro J hJ x hx r
    have : J.IsMaximal := hJ
    have hcomap : (J.comap (φ : R →+* S)).IsMaximal := Ideal.comap_isMaximal_of_equiv φ
    have hx' : φ.symm x ∈ J.comap (φ : R →+* S) := by
      rw [Ideal.mem_comap]
      simpa using hx
    have := h _ hcomap _ hx' (φ.symm r)
    rw [Ideal.mem_comap] at this
    simpa using this

section

universe v w

theorem P96_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P96 : RingProperty).left R) : (P96 : RingProperty).left S := by
  intro J hJ x hx r
  have : J.IsMaximal := hJ
  have hcomap : (J.comap (φ : R →+* S)).IsMaximal := Ideal.comap_isMaximal_of_equiv φ
  have hx' : φ.symm x ∈ J.comap (φ : R →+* S) := by
    rw [Ideal.mem_comap]
    simpa using hx
  have := h _ hcomap _ hx' (φ.symm r)
  rw [Ideal.mem_comap] at this
  simpa using this

/-- `P96` ("quasi-duo") is invariant under `ULift`. -/
theorem P96.ulift_iff : RingPropertyULifts.{v, w} P96 P96 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P96_transfer ULift.ringEquiv h, fun h => P96_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
