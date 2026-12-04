/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Tactic.Positivity.Finset

/-! # Database of Ring Theory property 000137 -/

@[expose] public section

namespace DartLean

universe u

/-- Transfer of "the integral closure of `R` in its fraction field is a finitely generated
`R`-module" along a ring isomorphism `φ : R ≃+* S` (`R` and `S` need not share a universe).

The isomorphism `φ` induces `ψ : FractionRing R ≃+* FractionRing S`
(`IsFractionRing.ringEquivOfRingEquiv`), `ψ` carries integral elements to integral elements
in both directions (`IsIntegral.map_of_comp_eq`), and the resulting isomorphism of integral
closures is compatible with `φ`, so `Module.Finite.of_equiv_equiv` applies. -/
theorem Module.Finite.integralClosure_fractionRing_of_ringEquiv' {R S : Type*}
    [CommRing R] [CommRing S] (φ : R ≃+* S)
    [Module.Finite R (integralClosure R (FractionRing R))] :
    Module.Finite S (integralClosure S (FractionRing S)) := by
  set ψ : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv φ with hψ
  have hfwdcomp : (algebraMap S (FractionRing S)).comp (φ : R →+* S)
      = (ψ : FractionRing R →+* FractionRing S).comp (algebraMap R (FractionRing R)) := by
    ext r
    simp [hψ]
  have hbwdcomp : (algebraMap R (FractionRing R)).comp (φ.symm : S →+* R)
      = (ψ.symm : FractionRing S →+* FractionRing R).comp (algebraMap S (FractionRing S)) := by
    ext s
    simp [hψ]
  have hfwd : ∀ x : FractionRing R, x ∈ integralClosure R (FractionRing R) →
      ψ x ∈ integralClosure S (FractionRing S) := fun x hx =>
    IsIntegral.map_of_comp_eq (φ : R →+* S) (ψ : FractionRing R →+* FractionRing S) hfwdcomp hx
  have hbwd : ∀ y : FractionRing S, y ∈ integralClosure S (FractionRing S) →
      ψ.symm y ∈ integralClosure R (FractionRing R) := fun y hy =>
    IsIntegral.map_of_comp_eq (φ.symm : S →+* R) (ψ.symm : FractionRing S →+* FractionRing R)
      hbwdcomp hy
  let e : integralClosure R (FractionRing R) ≃+* integralClosure S (FractionRing S) :=
    { toFun := fun x => ⟨ψ x, hfwd x x.property⟩
      invFun := fun y => ⟨ψ.symm y, hbwd y y.property⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun x y => by ext; simp
      map_add' := fun x y => by ext; simp }
  refine Module.Finite.of_equiv_equiv φ e ?_
  ext r
  exact congrArg Subtype.val (Subtype.ext (by simp [e, hψ]))

/-- `PROP_000137` — **N-1**: a (commutative) domain `R` whose integral closure in its quotient
field is a finitely generated `R`-module.

DART marks this property `commutative_only`, so commutativity is wrapped existentially over the
ambient `Ring R` via `IsMulCommutative.instCommRing`, and the property is symmetric via
`SymmetricRingProperty.ofIsMulCommutative`.

The quotient field is taken to be Mathlib's canonical `FractionRing R = Localization R⁰`; since
any two fraction fields of `R` are canonically `R`-isomorphic
(`IsFractionRing.algEquiv`), this is no loss of generality. -/
@[dart_property]
def P137 : SymmetricRingProperty := .ofCommRingProperty
  (fun (R : Type u) [CommRing R] ↦
    IsDomain R ∧ Module.Finite R (integralClosure R (FractionRing R)))
  (fun {R S : Type u} [CommRing R] [CommRing S] (φ : R ≃+* S) h ↦ by
    obtain ⟨hdom, hfin⟩ := h
    exact ⟨φ.isDomain_iff.mp hdom, Module.Finite.integralClosure_fractionRing_of_ringEquiv' φ⟩)

section

universe v w

/-- Heterogeneous transfer of `P137`'s predicate along a ring isomorphism of commutative
rings. -/
theorem P137.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : IsDomain R ∧ Module.Finite R (integralClosure R (FractionRing R))) :
    IsDomain S ∧ Module.Finite S (integralClosure S (FractionRing S)) := by
  obtain ⟨hdom, hfin⟩ := h
  exact ⟨φ.isDomain_iff.mp hdom, Module.Finite.integralClosure_fractionRing_of_ringEquiv' φ⟩

/-- `P137` is invariant under `ULift`. -/
theorem P137.ulift_iff : RingPropertyULifts.{v, w} P137 P137 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P137.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P137.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
