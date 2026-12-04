/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Algebra.Module.ULift

/-! # Database of Ring Theory property 000072 -/

@[expose] public section

namespace DartLean

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- DART `PROP_000072`, "Rickart" (also known as *principally projective* / *p.p.* rings):
for any `x ∈ R`, the annihilator of `x` is a direct summand of `R`.

DART states this on the right ("the right annihilator of `x` is a summand of `R`") and marks
`PROP_000072` `symmetric: false`; per this repo's convention we formalize the *left*-handed
version: for every `x : R`, the left annihilator `{r : R | r * x = 0}` — which as a left
`R`-submodule of `R` is `LinearMap.ker (LinearMap.mulRight R x)`, the kernel of the left
`R`-linear map `r ↦ r * x` — is a direct summand of `R` as a left `R`-module, i.e. admits a
complement in the lattice of left ideals.

Left and right Rickart genuinely differ, so `.left`/`.right` must be tracked separately per
ring; this stays a plain `RingProperty`. -/
@[dart_property]
def P72 : RingProperty where
  toPred R := ∀ x : R, ∃ p : Submodule R R, IsCompl (LinearMap.ker (LinearMap.mulRight R x)) p
  well_defined {R S} _ _ φ h y := by
    obtain ⟨p, hp⟩ := h (φ.symm y)
    refine ⟨Submodule.map φ.toSemilinearEquiv.toLinearMap p, ?_⟩
    -- The left annihilator of `φ.symm y` in `R` is carried onto the left annihilator of `y` in
    -- `S` by `φ`.
    have key : Submodule.map φ.toSemilinearEquiv.toLinearMap
        (LinearMap.ker (LinearMap.mulRight R (φ.symm y))) =
        LinearMap.ker (LinearMap.mulRight S y) := by
      ext s
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.mulRight_apply]
      constructor
      · rintro ⟨r, hr, rfl⟩
        have h1 : φ (r * φ.symm y) = 0 := by rw [hr, map_zero]
        simpa [map_mul] using h1
      · intro hs
        refine ⟨φ.symm s, ?_, ?_⟩
        · have h2 : φ.symm (s * y) = 0 := by rw [hs, map_zero]
          simpa [map_mul] using h2
        · simp
    -- `Submodule.map φ` is an order isomorphism of submodule lattices, so it preserves `IsCompl`.
    have := (Submodule.orderIsoMapComap φ.toSemilinearEquiv).isCompl hp
    rwa [Submodule.orderIsoMapComap_apply, Submodule.orderIsoMapComap_apply, key] at this

section

universe v w

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The `P72.well_defined` argument, restated heterogeneously (verbatim copy — the proof itself
never uses same-universe-ness). -/
theorem P72.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ x : R, ∃ p : Submodule R R, IsCompl (LinearMap.ker (LinearMap.mulRight R x)) p) :
    ∀ x : S, ∃ p : Submodule S S, IsCompl (LinearMap.ker (LinearMap.mulRight S x)) p := fun y => by
  obtain ⟨p, hp⟩ := h (φ.symm y)
  refine ⟨Submodule.map φ.toSemilinearEquiv.toLinearMap p, ?_⟩
  have key : Submodule.map φ.toSemilinearEquiv.toLinearMap
      (LinearMap.ker (LinearMap.mulRight R (φ.symm y))) =
      LinearMap.ker (LinearMap.mulRight S y) := by
    ext s
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.mulRight_apply]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h1 : φ (r * φ.symm y) = 0 := by rw [hr, map_zero]
      simpa [map_mul] using h1
    · intro hs
      refine ⟨φ.symm s, ?_, ?_⟩
      · have h2 : φ.symm (s * y) = 0 := by rw [hs, map_zero]
        simpa [map_mul] using h2
      · simp
  have := (Submodule.orderIsoMapComap φ.toSemilinearEquiv).isCompl hp
  rwa [Submodule.orderIsoMapComap_apply, Submodule.orderIsoMapComap_apply, key] at this

/-- `P72` (left Rickart) is invariant under `ULift`. -/
theorem P72.ulift_iff : RingPropertyULifts.{v, w} P72 P72 := fun {R : Type v} [Ring R] => by
  constructor
  · intro h
    have h' : ∀ x : ULift.{w} R, ∃ p : Submodule (ULift.{w} R) (ULift.{w} R),
        IsCompl (LinearMap.ker (LinearMap.mulRight (ULift.{w} R) x)) p := h
    exact P72.transfer ULift.ringEquiv h'
  · intro h
    have h' : ∀ x : R, ∃ p : Submodule R R, IsCompl (LinearMap.ker (LinearMap.mulRight R x)) p := h
    exact P72.transfer ULift.ringEquiv.symm h'

end

end DartLean
