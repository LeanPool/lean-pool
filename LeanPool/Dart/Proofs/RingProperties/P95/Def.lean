/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! ### Extending homomorphisms from ideals to the whole ring

DART's `PROP_000095` (principally injective), `PROP_000107` (simple-injective) and
`PROP_000108` (FI-injective) are all of the shape "every `R`-linear map `T →ₗ[R] R` from an
ideal `T` in some class extends to an endomorphism of `R` as a module over itself".

The declarations in this namespace package up the common statement and, more importantly, the
common `well_defined` transport along a ring isomorphism; `P107`/`P108` reuse them.
-/

@[expose] public section

universe u

namespace DartLean



namespace IdealHomExtension

variable {R S : Type u} [Ring R] [Ring S]

/-- `Extends f` (for `f : I →ₗ[R] R` with `I` a left ideal of `R`) says that `f` extends to an
endomorphism of `R` as a left module over itself, i.e. there is `g : R →ₗ[R] R` agreeing with
`f` on `I`. -/
def Extends {I : Ideal R} (f : I →ₗ[R] R) : Prop :=
  ∃ g : R →ₗ[R] R, ∀ (x : R) (hx : x ∈ I), g x = f ⟨x, hx⟩

/-- Pull an `S`-linear map `f : I →ₗ[S] S` back along a ring isomorphism `φ : R ≃+* S` to an
`R`-linear map on an ideal `J` of `R` that `φ` maps into `I`. -/
def pullback (φ : R ≃+* S) {I : Ideal S} (f : I →ₗ[S] S) (J : Ideal R)
    (hJ : ∀ x ∈ J, φ x ∈ I) : J →ₗ[R] R where
  toFun x := φ.symm (f ⟨φ x.val, hJ x.val x.property⟩)
  map_add' x y := by
    have hx : (⟨φ (x : R) + φ (y : R), I.add_mem (hJ _ x.property) (hJ _ y.property)⟩ : I)
        = ⟨φ (x : R), hJ _ x.property⟩ + ⟨φ (y : R), hJ _ y.property⟩ := rfl
    simp only [Submodule.coe_add, map_add, hx]
  map_smul' r x := by
    have hx : (⟨φ r * φ (x : R), I.smul_mem (φ r) (hJ _ x.property)⟩ : I)
        = φ r • (⟨φ (x : R), hJ _ x.property⟩ : I) := rfl
    simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul, map_mul, hx, map_smul,
      RingEquiv.symm_apply_apply]

theorem pullback_apply (φ : R ≃+* S) {I : Ideal S} (f : I →ₗ[S] S) (J : Ideal R)
    (hJ : ∀ x ∈ J, φ x ∈ I) (x : J) :
    pullback φ f J hJ x = φ.symm (f ⟨φ x.val, hJ x.val x.property⟩) := rfl

/-- The range of the pullback is the `φ`-preimage of the range, provided `φ` maps `J` *onto*
`I`. -/
theorem range_pullback (φ : R ≃+* S) {I : Ideal S} (f : I →ₗ[S] S) (J : Ideal R)
    (hJ : ∀ x ∈ J, φ x ∈ I) (hJ' : ∀ y ∈ I, φ.symm y ∈ J) :
    LinearMap.range (pullback φ f J hJ) = Ideal.comap φ (LinearMap.range f) := by
  ext r
  simp only [LinearMap.mem_range, Ideal.mem_comap]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨φ x.val, hJ x.val x.property⟩, by simp [pullback_apply]⟩
  · rintro ⟨z, hz⟩
    refine ⟨⟨φ.symm (z : S), hJ' _ z.property⟩, ?_⟩
    rw [pullback_apply]
    have : (⟨φ (φ.symm (z : S)), hJ _ (hJ' _ z.property)⟩ : I) = z := Subtype.ext (by simp)
    rw [this, hz]
    simp

/-- Transport the extension property along a ring isomorphism: if the pullback of `f` to the
ideal `J` of `R` extends, then `f` itself extends. -/
theorem Extends.transfer (φ : R ≃+* S) {I : Ideal S} (f : I →ₗ[S] S) (J : Ideal R)
    (hJ : ∀ x ∈ J, φ x ∈ I) (hJ' : ∀ y ∈ I, φ.symm y ∈ J)
    (h : Extends (pullback φ f J hJ)) : Extends f := by
  obtain ⟨G, hG⟩ := h
  refine ⟨{ toFun := fun y => φ (G (φ.symm y))
            map_add' := by intro y z; simp
            map_smul' := by
              intro s y
              simp only [smul_eq_mul, RingHom.id_apply, map_mul]
              rw [show φ.symm s * φ.symm y = φ.symm s • φ.symm y from rfl, map_smul]
              simp [smul_eq_mul] }, ?_⟩
  intro y hy
  change φ (G (φ.symm y)) = f ⟨y, hy⟩
  rw [hG (φ.symm y) (hJ' y hy), pullback_apply]
  have : (⟨φ (φ.symm y), hJ _ (hJ' y hy)⟩ : I) = ⟨y, hy⟩ := Subtype.ext (by simp)
  rw [this, RingEquiv.apply_symm_apply]

theorem span_singleton_map' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (a : S) :
    ∀ x ∈ Ideal.span {φ.symm a}, φ x ∈ Ideal.span ({a} : Set S) := by
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact Submodule.mem_span_singleton.mpr ⟨φ c, by simp [smul_eq_mul]⟩

theorem span_singleton_symm_map' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (a : S) :
    ∀ y ∈ Ideal.span ({a} : Set S), φ.symm y ∈ Ideal.span {φ.symm a} := by
  intro y hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact Submodule.mem_span_singleton.mpr ⟨φ.symm c, by simp [smul_eq_mul]⟩

end IdealHomExtension

/-- `PROP_000095`, "principally injective" (P-injective): DART states it as "homomorphisms from
principal right ideals of the ring into the ring extend to endomorphisms of the ring".

Per this project's left-handed convention we use Mathlib's `Ideal R` (`= Submodule R R`,
the lattice of *left* ideals) and left-module endomorphisms of `R`, rather than flipping to
`Rᵐᵒᵖ`; DART records `symmetric = false` for this property, so this is a plain `RingProperty`
and the two sides genuinely differ for some rings. -/
@[dart_property]
def P95 : RingProperty where
  toPred R := ∀ (a : R) (f : (Ideal.span {a} : Ideal R) →ₗ[R] R), IdealHomExtension.Extends f
  well_defined φ h a f :=
    IdealHomExtension.Extends.transfer φ f (Ideal.span {φ.symm a})
      (IdealHomExtension.span_singleton_map' φ a) (IdealHomExtension.span_singleton_symm_map' φ a)
      (h (φ.symm a) _)

section

universe v w

namespace IdealHomExtension

/-- Heterogeneous version of `IdealHomExtension.pullback`: `R` and `S` are no longer pinned to
the same universe, which lets it consume `ULift.ringEquiv`. -/
def pullback' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) {I : Ideal S} (f : I →ₗ[S] S)
    (J : Ideal R) (hJ : ∀ x ∈ J, φ x ∈ I) : J →ₗ[R] R where
  toFun x := φ.symm (f ⟨φ x.val, hJ x.val x.property⟩)
  map_add' x y := by
    have hx : (⟨φ (x : R) + φ (y : R), I.add_mem (hJ _ x.property) (hJ _ y.property)⟩ : I)
        = ⟨φ (x : R), hJ _ x.property⟩ + ⟨φ (y : R), hJ _ y.property⟩ := rfl
    simp only [Submodule.coe_add, map_add, hx]
  map_smul' r x := by
    have hx : (⟨φ r * φ (x : R), I.smul_mem (φ r) (hJ _ x.property)⟩ : I)
        = φ r • (⟨φ (x : R), hJ _ x.property⟩ : I) := rfl
    simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul, map_mul, hx, map_smul,
      RingEquiv.symm_apply_apply]

theorem pullback'_apply {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) {I : Ideal S}
    (f : I →ₗ[S] S) (J : Ideal R) (hJ : ∀ x ∈ J, φ x ∈ I) (x : J) :
    pullback' φ f J hJ x = φ.symm (f ⟨φ x.val, hJ x.val x.property⟩) := rfl

theorem range_pullback' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) {I : Ideal S}
    (f : I →ₗ[S] S) (J : Ideal R) (hJ : ∀ x ∈ J, φ x ∈ I) (hJ' : ∀ y ∈ I, φ.symm y ∈ J) :
    LinearMap.range (pullback' φ f J hJ) = Ideal.comap φ (LinearMap.range f) := by
  ext r
  simp only [LinearMap.mem_range, Ideal.mem_comap]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨φ x.val, hJ x.val x.property⟩, by simp [pullback'_apply]⟩
  · rintro ⟨z, hz⟩
    refine ⟨⟨φ.symm (z : S), hJ' _ z.property⟩, ?_⟩
    rw [pullback'_apply]
    have : (⟨φ (φ.symm (z : S)), hJ _ (hJ' _ z.property)⟩ : I) = z := Subtype.ext (by simp)
    rw [this, hz]
    simp

theorem Extends.transfer' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) {I : Ideal S}
    (f : I →ₗ[S] S) (J : Ideal R) (hJ : ∀ x ∈ J, φ x ∈ I) (hJ' : ∀ y ∈ I, φ.symm y ∈ J)
    (h : Extends (pullback' φ f J hJ)) : Extends f := by
  obtain ⟨G, hG⟩ := h
  refine ⟨{ toFun := fun y => φ (G (φ.symm y))
            map_add' := by intro y z; simp
            map_smul' := by
              intro s y
              simp only [smul_eq_mul, RingHom.id_apply, map_mul]
              rw [show φ.symm s * φ.symm y = φ.symm s • φ.symm y from rfl, map_smul]
              simp [smul_eq_mul] }, ?_⟩
  intro y hy
  change φ (G (φ.symm y)) = f ⟨y, hy⟩
  rw [hG (φ.symm y) (hJ' y hy), pullback'_apply]
  have : (⟨φ (φ.symm y), hJ _ (hJ' y hy)⟩ : I) = ⟨y, hy⟩ := Subtype.ext (by simp)
  rw [this, RingEquiv.apply_symm_apply]

end IdealHomExtension

open IdealHomExtension in
theorem P95_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P95 : RingProperty).left R) : (P95 : RingProperty).left S := by
  change ∀ (a : S) (f : (Ideal.span {a} : Ideal S) →ₗ[S] S), Extends f
  have h : ∀ (a : R) (f : (Ideal.span {a} : Ideal R) →ₗ[R] R), Extends f := h
  intro a f
  exact Extends.transfer' φ f (Ideal.span {φ.symm a})
    (span_singleton_map' φ a) (span_singleton_symm_map' φ a) (h (φ.symm a) _)

/-- `P95` ("principally injective") is invariant under `ULift`. -/
theorem P95.ulift_iff : RingPropertyULifts.{v, w} P95 P95 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P95_transfer ULift.ringEquiv h, fun h => P95_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
