/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P95.Def
public import Mathlib.RingTheory.Finiteness.Ideal

/-! # Database of Ring Theory property 000108 -/

@[expose] public section

namespace DartLean

open IdealHomExtension

/-- `PROP_000108`, "FI-injective": DART states it as "if `T` is a right ideal of `R`, and
`f : T → R` is such that `f(T)` is finitely generated, then `f` can be extended to `R → R`".

`f(T)` is `LinearMap.range f`, a submodule of `R` as a module over itself, and "finitely
generated" is `Submodule.FG`.

Per this project's left-handed convention we use Mathlib's `Ideal R`
(`= Submodule R R`, the lattice of *left* ideals) and left-module homomorphisms rather than
flipping to `Rᵐᵒᵖ`; DART records `symmetric = false`, so this is a plain `RingProperty`. -/
@[dart_property]
def P108 : RingProperty where
  toPred R := ∀ (T : Ideal R) (f : T →ₗ[R] R), (LinearMap.range f).FG → Extends f
  well_defined φ h I f hfg := by
    have hJ : ∀ x ∈ Ideal.comap φ I, φ x ∈ I := fun x hx => hx
    have hJ' : ∀ y ∈ I, φ.symm y ∈ Ideal.comap φ I := fun y hy => by
      change φ (φ.symm y) ∈ I
      simpa using hy
    refine Extends.transfer φ f _ hJ hJ' (h _ (pullback φ f _ hJ) ?_)
    rw [range_pullback φ f _ hJ hJ',
      show Ideal.comap φ (LinearMap.range f) = Ideal.map φ.symm.toRingHom (LinearMap.range f) from
        (Ideal.map_symm φ).symm]
    exact Ideal.FG.map hfg φ.symm.toRingHom

section

universe v w

open IdealHomExtension in
theorem P108_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P108 : RingProperty).left R) : (P108 : RingProperty).left S := by
  change ∀ (T : Ideal S) (f : T →ₗ[S] S), (LinearMap.range f).FG → Extends f
  have h : ∀ (T : Ideal R) (f : T →ₗ[R] R), (LinearMap.range f).FG → Extends f := h
  intro I f hfg
  have hJ : ∀ x ∈ Ideal.comap φ I, φ x ∈ I := fun x hx => hx
  have hJ' : ∀ y ∈ I, φ.symm y ∈ Ideal.comap φ I := fun y hy => by
    change φ (φ.symm y) ∈ I
    simpa using hy
  refine Extends.transfer' φ f _ hJ hJ' (h _ (pullback' φ f _ hJ) ?_)
  rw [range_pullback' φ f _ hJ hJ',
    show Ideal.comap φ (LinearMap.range f) = Ideal.map φ.symm.toRingHom (LinearMap.range f) from
      (Ideal.map_symm φ).symm]
  exact Ideal.FG.map hfg φ.symm.toRingHom

/-- `P108` ("FI-injective") is invariant under `ULift`. -/
theorem P108.ulift_iff : RingPropertyULifts.{v, w} P108 P108 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P108_transfer ULift.ringEquiv h, fun h => P108_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
