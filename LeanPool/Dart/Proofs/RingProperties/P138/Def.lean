/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Positivity.Finset
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`
public import LeanPool.Dart.Proofs.Framework.ULiftShrink

/-! # Database of Ring Theory property 000138 -/

@[expose] public section

namespace DartLean

universe u

/-- If `φ : R ≃+* S` is compatible with two algebra structures on the same ring `L`, then the
integral closures of `R` and of `S` in `L` have the same underlying set, so module-finiteness of
one over its base transfers to the other. -/
theorem Module.Finite.integralClosure_of_ringEquiv {R S L : Type*} [CommRing R] [CommRing S]
    [CommRing L] [Algebra R L] [Algebra S L] (φ : R ≃+* S)
    (hcompat : (algebraMap S L).comp (φ : R →+* S) = algebraMap R L)
    [Module.Finite R (integralClosure R L)] : Module.Finite S (integralClosure S L) := by
  have hcompat' : (algebraMap R L).comp (φ.symm : S →+* R) = algebraMap S L := by
    ext s
    simpa using (congrArg (fun f : R →+* L => f (φ.symm s)) hcompat).symm
  -- `x ∈ integralClosure R L` is definitionally `IsIntegral R x` (`mem_integralClosure_iff`).
  have hfwd : ∀ x : L, x ∈ integralClosure R L → x ∈ integralClosure S L := fun x hx => by
    have hx' : IsIntegral R x := hx
    have h := IsIntegral.map_of_comp_eq (φ : R →+* S) (RingHom.id L)
      (by rw [RingHom.id_comp]; exact hcompat) hx'
    simp only [RingHom.id_apply] at h
    exact h
  have hbwd : ∀ x : L, x ∈ integralClosure S L → x ∈ integralClosure R L := fun x hx => by
    have hx' : IsIntegral S x := hx
    have h := IsIntegral.map_of_comp_eq (φ.symm : S →+* R) (RingHom.id L)
      (by rw [RingHom.id_comp]; exact hcompat') hx'
    simp only [RingHom.id_apply] at h
    exact h
  let e : integralClosure R L ≃+* integralClosure S L :=
    { toFun := fun x => ⟨x, hfwd x x.property⟩
      invFun := fun y => ⟨y, hbwd y y.property⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun x y => by ext; simp
      map_add' := fun x y => by ext; simp }
  refine Module.Finite.of_equiv_equiv φ e ?_
  ext r
  simpa [e] using congrArg (fun f : R →+* L => f r) hcompat

/-- The N-2 / *Japanese* condition on a commutative ring `A`, without the domain hypothesis: for
every finite field extension `L` of the fraction field of `A`, the integral closure of `A` in `L` is
a finitely generated `A`-module. `P138` is `IsDomain A ∧ P138.IsJapanese A`, and `P139` asks it of
every finitely generated domain over `R`.

`K` is Mathlib's canonical `FractionRing A = Localization A⁰`, `L` ranges over fields in the same
universe as `A` (no loss of generality: every finite extension of `K` is a quotient of `K[X]`), and
"finite extension" is spelled `Module.Finite (FractionRing A) L` rather than `FiniteDimensional`,
because `FractionRing A` is only known to be a field once `IsDomain A` is in scope. -/
def P138.IsJapanese (A : Type u) [CommRing A] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra A L] [Algebra (FractionRing A) L]
    [IsScalarTower A (FractionRing A) L], Module.Finite (FractionRing A) L →
      Module.Finite A (integralClosure A L)

/-- `PROP_000138` — **N-2** (a.k.a. a *Japanese* ring; *not* a Nagata ring, which is `P140`): a
    (commutative) domain `R`
such that for every finite field extension `L` of its quotient field `K`, the integral closure
of `R` in `L` is a finitely generated `R`-module.

`K` is taken to be Mathlib's canonical `FractionRing R = Localization R⁰`, and `L` ranges over
field extensions of `K` living in the same universe as `R` (every finite extension of `K` is
isomorphic to such an `L`, being a quotient of `K[X]`), carrying an `R`-algebra structure
compatible with the `K`-algebra structure (`IsScalarTower R K L`). "Finite extension" is
`Module.Finite (FractionRing R) L`, i.e. `FiniteDimensional` — spelled via `Module.Finite`
because `FractionRing R` is only known to be a field once `IsDomain R` is in scope, whereas
`Module.Finite` makes sense for the ambient `CommRing` structure.

DART marks this property `commutative_only`, so commutativity is wrapped existentially over the
ambient `Ring R` via `IsMulCommutative.instCommRing`, and the property is symmetric via
`SymmetricRingProperty.ofCommRingProperty`. -/
@[dart_property]
def P138 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ IsDomain R ∧ P138.IsJapanese R)
  (fun {R S} _ _ φ h ↦ by
    obtain ⟨hdom, hN2⟩ := h
    refine ⟨φ.isDomain_iff.mp hdom, ?_⟩
    intro L _ _ _ _ hfd
    -- The isomorphism of fraction fields induced by `φ`.
    let ψ : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv φ
    have hψ : (algebraMap S (FractionRing S)).comp (φ : R →+* S)
        = (ψ : FractionRing R →+* FractionRing S).comp (algebraMap R (FractionRing R)) := by
      ext r; simp [ψ]
    -- Pull the `S`-algebra and `FractionRing S`-algebra structures on `L` back along `φ` and `ψ`.
    let : Algebra R L := ((algebraMap S L).comp (φ : R →+* S)).toAlgebra
    let : Algebra (FractionRing R) L :=
      ((algebraMap (FractionRing S) L).comp (ψ : FractionRing R →+* FractionRing S)).toAlgebra
    have hRL : (algebraMap S L).comp (φ : R →+* S) = algebraMap R L :=
      (RingHom.algebraMap_toAlgebra _).symm
    have hKL : (algebraMap (FractionRing S) L).comp (ψ : FractionRing R →+* FractionRing S)
        = algebraMap (FractionRing R) L := (RingHom.algebraMap_toAlgebra _).symm
    have htower : IsScalarTower R (FractionRing R) L := by
      refine IsScalarTower.of_algebraMap_eq fun r => ?_
      have h1 : algebraMap R L r = algebraMap S L (φ r) := by rw [← hRL]; rfl
      have h2 : algebraMap (FractionRing R) L (algebraMap R (FractionRing R) r)
          = algebraMap (FractionRing S) L (ψ (algebraMap R (FractionRing R) r)) := by
        rw [← hKL]; rfl
      have h3 : ψ (algebraMap R (FractionRing R) r) = algebraMap S (FractionRing S) (φ r) := by
        simpa using (congrArg (fun f : R →+* FractionRing S => f r) hψ).symm
      rw [h1, h2, h3, ← IsScalarTower.algebraMap_apply S (FractionRing S) L]
    have hfdR : Module.Finite (FractionRing R) L := by
      have : Module.Finite (FractionRing S) L := hfd
      refine Module.Finite.of_equiv_equiv ψ.symm (RingEquiv.refl L) ?_
      ext x
      simpa using (congrArg (fun f : FractionRing R →+* L => f (ψ.symm x)) hKL).symm
    have := hN2 L hfdR
    exact Module.Finite.integralClosure_of_ringEquiv φ hRL)

section

universe b c v w

/-- The N-2 condition quantified over fields in `R`'s own universe implies it for fields `L` in
*any* universe: shrink `L` to a `FractionRing R`-isomorphic copy `L₀` in `R`'s universe
(`exists_field_shrink`), apply the hypothesis there, and move the integral closure back along
`AlgEquiv.mapIntegralClosure`. -/
theorem japanese_any_universe {R : Type a} [CommRing R]
    (h : ∀ (L : Type a) [Field L] [Algebra R L] [Algebra (FractionRing R) L]
      [IsScalarTower R (FractionRing R) L], Module.Finite (FractionRing R) L →
        Module.Finite R (integralClosure R L))
    (L : Type c) [Field L] [Algebra R L] [Algebra (FractionRing R) L]
    [IsScalarTower R (FractionRing R) L] (hfd : Module.Finite (FractionRing R) L) :
    Module.Finite R (integralClosure R L) := by
  obtain ⟨L₀, _, _, hfd₀, ⟨e⟩⟩ := exists_field_shrink (K := FractionRing R) hfd
  let _ : Algebra R L₀ :=
    ((algebraMap (FractionRing R) L₀).comp (algebraMap R (FractionRing R))).toAlgebra
  have : IsScalarTower R (FractionRing R) L₀ := IsScalarTower.of_algebraMap_eq' rfl
  have h₀ := h L₀ hfd₀
  exact Module.Finite.equiv (e.restrictScalars R).mapIntegralClosure.toLinearEquiv

/-- Universe-heterogeneous transport of the N-2 condition along `φ : R ≃+* S`: the hypothesis
quantifies over fields in `R`'s universe, the conclusion is for a field `L` in an arbitrary
universe. Same bookkeeping as `P138.well_defined`, with `japanese_any_universe` in place of the
direct application of the hypothesis. -/
theorem japanese_of_ringEquiv {R : Type a} {S : Type b} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (hN2 : ∀ (L : Type a) [Field L] [Algebra R L] [Algebra (FractionRing R) L]
      [IsScalarTower R (FractionRing R) L], Module.Finite (FractionRing R) L →
        Module.Finite R (integralClosure R L))
    (L : Type c) [Field L] [Algebra S L] [Algebra (FractionRing S) L]
    [IsScalarTower S (FractionRing S) L] (hfd : Module.Finite (FractionRing S) L) :
    Module.Finite S (integralClosure S L) := by
  let ψ : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv φ
  have hψ : (algebraMap S (FractionRing S)).comp (φ : R →+* S)
      = (ψ : FractionRing R →+* FractionRing S).comp (algebraMap R (FractionRing R)) := by
    ext r; simp [ψ]
  let : Algebra R L := ((algebraMap S L).comp (φ : R →+* S)).toAlgebra
  let : Algebra (FractionRing R) L :=
    ((algebraMap (FractionRing S) L).comp (ψ : FractionRing R →+* FractionRing S)).toAlgebra
  have hRL : (algebraMap S L).comp (φ : R →+* S) = algebraMap R L :=
    (RingHom.algebraMap_toAlgebra _).symm
  have hKL : (algebraMap (FractionRing S) L).comp (ψ : FractionRing R →+* FractionRing S)
      = algebraMap (FractionRing R) L := (RingHom.algebraMap_toAlgebra _).symm
  have htower : IsScalarTower R (FractionRing R) L := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    have h1 : algebraMap R L r = algebraMap S L (φ r) := by rw [← hRL]; rfl
    have h2 : algebraMap (FractionRing R) L (algebraMap R (FractionRing R) r)
        = algebraMap (FractionRing S) L (ψ (algebraMap R (FractionRing R) r)) := by
      rw [← hKL]; rfl
    have h3 : ψ (algebraMap R (FractionRing R) r) = algebraMap S (FractionRing S) (φ r) := by
      simpa using (congrArg (fun f : R →+* FractionRing S => f r) hψ).symm
    rw [h1, h2, h3, ← IsScalarTower.algebraMap_apply S (FractionRing S) L]
  have hfdR : Module.Finite (FractionRing R) L := by
    refine Module.Finite.of_equiv_equiv ψ.symm (RingEquiv.refl L) ?_
    ext x
    simpa using (congrArg (fun f : FractionRing R →+* L => f (ψ.symm x)) hKL).symm
  have := japanese_any_universe hN2 L hfdR
  exact Module.Finite.integralClosure_of_ringEquiv φ hRL

/-- `P138` is invariant under `ULift`: both directions are `japanese_of_ringEquiv` along
`ULift.ringEquiv` (resp. its inverse). -/
theorem P138.ulift_iff : RingPropertyULifts.{v, w} P138 P138 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hdom, hN2⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    refine ⟨hcommR, ULift.ringEquiv.isDomain_iff.mp hdom, fun L _ _ _ _ hfd => ?_⟩
    exact japanese_of_ringEquiv ULift.ringEquiv hN2 L hfd
  · rintro ⟨hcomm, hdom, hN2⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    refine ⟨hcommU, ULift.ringEquiv.isDomain_iff.mpr hdom, fun L _ _ _ _ hfd => ?_⟩
    exact japanese_of_ringEquiv ULift.ringEquiv.symm hN2 L hfd

end

end DartLean
