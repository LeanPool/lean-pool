/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.DedekindDomain.Basic
public import LeanPool.Dart.RingProperties.P1.Def -- `MulEquiv.isMulCommutative_iff`

/-! # Database of Ring Theory property 000111 -/

@[expose] public section

namespace DartLean

/-- `Ring.DimensionLEOne` transfer along a bijective ring hom: nonzero primes pull back to
nonzero primes, which are maximal by hypothesis on `R`, and maximality pushes back forward. -/
theorem Ring.DimensionLEOne.of_bijective {R S : Type*} [CommRing R] [CommRing S]
    [Ring.DimensionLEOne R] (f : R →+* S) (hf : Function.Bijective f) :
    Ring.DimensionLEOne S where
  maximalOfPrime {p} hp0 hpp := by
    have hcp : (Ideal.comap f p).IsPrime := Ideal.comap_isPrime f p
    have hne : Ideal.comap f p ≠ ⊥ := by
      intro he
      apply hp0
      have := congrArg (Ideal.map f) he
      rwa [Ideal.map_comap_of_surjective f hf.surjective, Ideal.map_bot] at this
    have hmax : (Ideal.comap f p).IsMaximal := Ring.DimensionLEOne.maximalOfPrime hne hcp
    have hpm : (Ideal.map f (Ideal.comap f p)).IsMaximal :=
      (Ideal.isMaximal_map_iff_of_bijective f hf).mpr hmax
    rwa [Ideal.map_comap_of_surjective f hf.surjective] at hpm

/-- `IsDedekindDomain`, restated via `isDedekindDomain_iff`/`isIntegrallyClosed_iff` (both
instantiated at `K := FractionRing A`, so the "integrally closed" clauses coincide literally)
as a conjunction of pieces that each transfer along a `CommRing` bijection: `IsDomain`,
`IsNoetherianRing`, `Ring.DimensionLEOne`, `IsIntegrallyClosed`. -/
theorem IsDedekindDomain.of_bijective {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R]
    (f : R →+* S) (hf : Function.Bijective f) : IsDedekindDomain S := by
  have hR := (isDedekindDomain_iff R (FractionRing R)).mp ‹IsDedekindDomain R›
  have hRic : IsIntegrallyClosed R := (isIntegrallyClosed_iff (FractionRing R)).mpr hR.2.2.2
  let e : R ≃+* S := RingEquiv.ofBijective f hf
  have hdom : IsDomain S := e.isDomain_iff.mp hR.1
  have hnoeth : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  have hdim1 : Ring.DimensionLEOne S := Ring.DimensionLEOne.of_bijective f hf
  have hic : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv e
  have hicS : ∀ {x : FractionRing S}, IsIntegral S x → ∃ y, algebraMap S (FractionRing S) y = x :=
    (isIntegrallyClosed_iff (FractionRing S)).mp hic
  exact (isDedekindDomain_iff S (FractionRing S)).mpr ⟨hdom, hnoeth, hdim1, hicS⟩

-- TODO: Technically the DART def is in terms of ideals being projective modules but a quick
-- loogle indicates that we don't have this equivalence in mathlib?
/-- DaRT property 000111, Dedekind domain. -/
@[dart_property]
def P111 : SymmetricRingProperty := .ofCommRingProperty
  (fun R => IsDedekindDomain R)
  (fun φ _ => IsDedekindDomain.of_bijective φ.toRingHom φ.bijective)

section

universe v w

/-- Shared by every `SymmetricRingProperty.ofCommRingProperty`-built property in this directory:
`IsMulCommutative` transfers along `ULift.ringEquiv`. -/
theorem isMulCommutative_ulift_iff {R : Type v} [Ring R] :
    IsMulCommutative (ULift.{w} R) ↔ IsMulCommutative R :=
  MulEquiv.isMulCommutative_iff ULift.ringEquiv.toMulEquiv

theorem P111.ulift_iff : RingPropertyULifts.{v, w} P111 P111 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    refine ⟨hcommR, ?_⟩
    have hD : IsDedekindDomain (ULift.{w} R) := hpred
    exact IsDedekindDomain.of_bijective ULift.ringEquiv.toRingHom
      (by simpa using ULift.ringEquiv.bijective)
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    refine ⟨hcommU, ?_⟩
    have hD : IsDedekindDomain R := hpred
    exact IsDedekindDomain.of_bijective ULift.ringEquiv.symm.toRingHom
      (by simpa using ULift.ringEquiv.symm.bijective)

end

end DartLean
