/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000088 -/

@[expose] public section

namespace DartLean

private theorem Ideal.isPrincipal_map {A B : Type*} [Ring A] [Ring B] (f : A ≃+* B) {I : Ideal A}
    (hI : I.IsPrincipal) : (Ideal.map (f : A →+* B) I).IsPrincipal := by
  obtain ⟨a, rfl⟩ := hI
  exact ⟨f a, by rw [Ideal.map_span, Set.image_singleton]; rfl⟩

/-- DART's "ACC principal": the ascending chain condition on principal ideals, phrased as
well-foundedness of `>` on the principal ideals of `R`. Mathlib's `WfDvdMonoid` only covers the
commutative case (`CommMonoidWithZero`), so it isn't reused here. -/
@[dart_property]
def P88 : RingProperty where
  toPred R := WellFoundedGT {I : Ideal R // I.IsPrincipal}
  well_defined {R S} _ _ φ h := by
    let e : {I : Ideal R // I.IsPrincipal} ≃ {J : Ideal S // J.IsPrincipal} :=
      { toFun := fun I => ⟨Ideal.map (φ : R →+* S) I.val, Ideal.isPrincipal_map φ I.property⟩
        invFun := fun J =>
          ⟨Ideal.map (φ.symm : S →+* R) J.val, Ideal.isPrincipal_map φ.symm J.property⟩
        left_inv := fun I => Subtype.ext (Ideal.map_of_equiv φ)
        right_inv := fun J => Subtype.ext (by
          have h1 := Ideal.map_of_equiv φ.symm (I := J.val)
          rwa [RingEquiv.symm_symm] at h1) }
    have hmonoFwd : Monotone e := fun I J hij => Ideal.map_mono hij
    have hmonoBwd : Monotone e.symm := fun I J hij => Ideal.map_mono hij
    let eOrd : {I : Ideal R // I.IsPrincipal} ≃o {J : Ideal S // J.IsPrincipal} :=
      e.toOrderIso hmonoFwd hmonoBwd
    have embed : (fun (x y : {J : Ideal S // J.IsPrincipal}) => y < x) ↪r
        (fun (x y : {I : Ideal R // I.IsPrincipal}) => y < x) :=
      ⟨eOrd.symm.toEquiv.toEmbedding, fun {a b} => by
        simp only [Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
        exact eOrd.symm.lt_iff_lt⟩
    exact RelEmbedding.wellFounded' embed

section

universe v w

private theorem P88.isPrincipal_map' {A : Type*} {B : Type*} [Ring A] [Ring B] (f : A ≃+* B)
    {I : Ideal A} (hI : I.IsPrincipal) : (Ideal.map (f : A →+* B) I).IsPrincipal := by
  obtain ⟨a, rfl⟩ := hI
  exact ⟨f a, by rw [Ideal.map_span, Set.image_singleton]; rfl⟩

/-- The `P88.well_defined` argument, restated heterogeneously (verbatim copy). -/
theorem P88.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : WellFoundedGT {I : Ideal R // I.IsPrincipal}) :
    WellFoundedGT {J : Ideal S // J.IsPrincipal} := by
  let e : {I : Ideal R // I.IsPrincipal} ≃ {J : Ideal S // J.IsPrincipal} :=
    { toFun := fun I => ⟨Ideal.map (φ : R →+* S) I.val, P88.isPrincipal_map' φ I.property⟩
      invFun := fun J =>
        ⟨Ideal.map (φ.symm : S →+* R) J.val, P88.isPrincipal_map' φ.symm J.property⟩
      left_inv := fun I => Subtype.ext (Ideal.map_of_equiv φ)
      right_inv := fun J => Subtype.ext (by
        have h1 := Ideal.map_of_equiv φ.symm (I := J.val)
        rwa [RingEquiv.symm_symm] at h1) }
  have hmonoFwd : Monotone e := fun I J hij => Ideal.map_mono hij
  have hmonoBwd : Monotone e.symm := fun I J hij => Ideal.map_mono hij
  let eOrd : {I : Ideal R // I.IsPrincipal} ≃o {J : Ideal S // J.IsPrincipal} :=
    e.toOrderIso hmonoFwd hmonoBwd
  have embed : (fun (x y : {J : Ideal S // J.IsPrincipal}) => y < x) ↪r
      (fun (x y : {I : Ideal R // I.IsPrincipal}) => y < x) :=
    ⟨eOrd.symm.toEquiv.toEmbedding, fun {a b} => by
      simp only [Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
      exact eOrd.symm.lt_iff_lt⟩
  exact RelEmbedding.wellFounded' embed

/-- `P88` (ACC principal) is invariant under `ULift`. -/
theorem P88.ulift_iff : RingPropertyULifts.{v, w} P88 P88 := fun {R : Type v} [Ring R] =>
  ⟨P88.transfer ULift.ringEquiv, P88.transfer ULift.ringEquiv.symm⟩

end

end DartLean
