/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Module.Projective
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000112 -/

@[expose] public section

universe u

namespace DartLean

namespace P112

end P112

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Transfer of "every finitely generated ideal is projective" along a ring isomorphism (possibly
between different universes).

The transport is genuinely semilinear: a ring isomorphism `φ : R ≃+* S` is only a `φ`-semilinear
equivalence `R ≃ₛₗ[φ] S` of the two rings viewed as modules over themselves, so the ideal
correspondence is `Submodule.comap`/`Submodule.map` along that semilinear equivalence and
projectivity transfers by Mathlib's semilinear `Module.Projective.of_equiv`. -/
theorem fgProjective_map' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, I.FG → Module.Projective R I) :
    ∀ J : Ideal S, J.FG → Module.Projective S J := by
  set e : R ≃ₛₗ[(φ : R →+* S)] S := φ.toSemilinearEquiv with he
  intro J hJ
  set I : Ideal R := Submodule.comap (e : R →ₛₗ[(φ : R →+* S)] S) J with hI
  have hIJ : Submodule.map (e : R →ₛₗ[(φ : R →+* S)] S) I = J :=
    Submodule.map_comap_eq_of_surjective e.surjective J
  have hIfg : I.FG := by
    rw [hI, Submodule.comap_equiv_eq_map_symm]
    exact Submodule.FG.map _ hJ
  have : Module.Projective R I := h I hIfg
  exact Module.Projective.of_equiv
    ((Submodule.equivMapOfInjective (e : R →ₛₗ[(φ : R →+* S)] S) e.injective I).trans
      (LinearEquiv.ofEq _ _ hIJ))

open P112 in
/-- DART's `PROP_000112`, "Prüfer domain": a domain whose finitely generated ideals are projective
modules. -/
@[dart_property]
def P112 : SymmetricRingProperty := .ofCommRingProperty
  (fun R => IsDomain R ∧ ∀ I : Ideal R, I.FG → Module.Projective R I)
  (fun φ ⟨hdom, hproj⟩ => ⟨φ.isDomain_iff.mp hdom, fgProjective_map' φ hproj⟩)

section

universe v w


attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
theorem P112.ulift_iff : RingPropertyULifts.{v, w} P112 P112 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hdom, hproj⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, ULift.ringEquiv.isDomain_iff.mp hdom, fgProjective_map' ULift.ringEquiv hproj⟩
  · rintro ⟨hcomm, hdom, hproj⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, ULift.ringEquiv.symm.isDomain_iff.mp hdom,
      fgProjective_map' ULift.ringEquiv.symm hproj⟩

end

end DartLean
