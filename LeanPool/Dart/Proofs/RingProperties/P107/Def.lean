/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P95.Def
public import Mathlib.RingTheory.SimpleModule.Basic

/-! # Database of Ring Theory property 000107 -/

@[expose] public section

namespace DartLean

open IdealHomExtension

/-- `PROP_000107`, "simple-injective": DART states it as "if `T` is a right ideal of `R`, and
`f : T → R` is such that `f(T)` is simple, then `f` can be extended to `R → R`".

`f(T)` is `LinearMap.range f`, a submodule of `R` as a module over itself, and "simple" is
Mathlib's `IsSimpleModule`.

Per this project's left-handed convention we use Mathlib's `Ideal R`
(`= Submodule R R`, the lattice of *left* ideals) and left-module homomorphisms rather than
flipping to `Rᵐᵒᵖ`; DART records `symmetric = false`, so this is a plain `RingProperty`. -/
@[dart_property]
def P107 : RingProperty where
  toPred R := ∀ (T : Ideal R) (f : T →ₗ[R] R),
    IsSimpleModule R (LinearMap.range f) → Extends f
  well_defined φ h I f hsimple := by
    have hJ : ∀ x ∈ Ideal.comap φ I, φ x ∈ I := fun x hx => hx
    have hJ' : ∀ y ∈ I, φ.symm y ∈ Ideal.comap φ I := fun y hy => by
      change φ (φ.symm y) ∈ I
      simpa using hy
    refine Extends.transfer φ f _ hJ hJ' (h _ (pullback φ f _ hJ) ?_)
    rw [isSimpleModule_iff_isAtom, range_pullback φ f _ hJ hJ']
    rw [isSimpleModule_iff_isAtom] at hsimple
    exact (φ.idealComapOrderIso.isAtom_iff (LinearMap.range f)).mpr hsimple

section

universe v w

open IdealHomExtension in
theorem P107_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P107 : RingProperty).left R) : (P107 : RingProperty).left S := by
  change ∀ (T : Ideal S) (f : T →ₗ[S] S), IsSimpleModule S (LinearMap.range f) → Extends f
  have h : ∀ (T : Ideal R) (f : T →ₗ[R] R), IsSimpleModule R (LinearMap.range f) → Extends f := h
  intro I f hsimple
  have hJ : ∀ x ∈ Ideal.comap φ I, φ x ∈ I := fun x hx => hx
  have hJ' : ∀ y ∈ I, φ.symm y ∈ Ideal.comap φ I := fun y hy => by
    change φ (φ.symm y) ∈ I
    simpa using hy
  refine Extends.transfer' φ f _ hJ hJ' (h _ (pullback' φ f _ hJ) ?_)
  rw [isSimpleModule_iff_isAtom, range_pullback' φ f _ hJ hJ']
  rw [isSimpleModule_iff_isAtom] at hsimple
  exact (φ.idealComapOrderIso.isAtom_iff (LinearMap.range f)).mpr hsimple

/-- `P107` ("simple-injective") is invariant under `ULift`. -/
theorem P107.ulift_iff : RingPropertyULifts.{v, w} P107 P107 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P107_transfer ULift.ringEquiv h, fun h => P107_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
