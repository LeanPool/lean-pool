/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Database of Ring Theory property 000153 -/

@[expose] public section

namespace DartLean

/-- A ring isomorphism `φ : R ≃+* S` carries the prime complement of `Ideal.comap φ 𝔫` onto
the prime complement of `𝔫`. -/
theorem map_primeCompl_comap {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (𝔫 : Ideal S) [𝔫.IsPrime] [(Ideal.comap (φ : R →+* S) 𝔫).IsPrime] :
    Submonoid.map (φ : R →+* S).toMonoidHom (Ideal.comap (φ : R →+* S) 𝔫).primeCompl =
      𝔫.primeCompl := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨φ.symm y, by simpa [Ideal.primeCompl, Ideal.mem_comap] using hy, by simp⟩

/-- DART's "almost Dedekind domain": a commutative integral domain that is either a field or
has all of its localizations at maximal ideals discrete valuation rings. -/
@[dart_property]
def P153 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∃ hd : IsDomain R, letI := hd
      IsField R ∨ ∀ (𝔪 : Ideal R) (hm : 𝔪.IsMaximal),
        letI := hm.isPrime
        let : IsDomain (Localization.AtPrime 𝔪) :=
          IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
        IsDiscreteValuationRing (Localization.AtPrime 𝔪))
  (fun {R S} _ _ φ h ↦ by
    obtain ⟨hdom, hp⟩ := h
    have hdomS : IsDomain S := φ.isDomain_iff.mp hdom
    refine ⟨hdomS, ?_⟩
    rcases hp with hfield | hloc
    · exact Or.inl (MulEquiv.isField hfield φ.symm.toMulEquiv)
    · refine Or.inr fun 𝔫 h𝔫 => ?_
      let := h𝔫.isPrime
      have h𝔪 : (Ideal.comap (φ : R →+* S) 𝔫).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective _ φ.surjective
      let := h𝔪.isPrime
      let : IsDomain (Localization.AtPrime (Ideal.comap (φ : R →+* S) 𝔫)) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors _
          (Ideal.comap (φ : R →+* S) 𝔫).primeCompl_le_nonZeroDivisors
      let : IsDomain (Localization.AtPrime 𝔫) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔫.primeCompl_le_nonZeroDivisors
      have hdvr := hloc _ h𝔪
      let e : Localization.AtPrime (Ideal.comap (φ : R →+* S) 𝔫) ≃+* Localization.AtPrime 𝔫 :=
        IsLocalization.ringEquivOfRingEquiv _ _ φ (map_primeCompl_comap φ 𝔫)
      exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e)

section

universe v w

/-- Heterogeneous transfer of `P153`'s predicate (almost Dedekind domain) along a ring
isomorphism of commutative rings (same argument as `P153.well_defined`, without pinning `R`
and `S` to a shared universe; `map_primeCompl_comap`, defined alongside `P153`, is already
stated for independent universes). -/
theorem P153.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : ∃ hd : IsDomain R, letI := hd
      IsField R ∨ ∀ (𝔪 : Ideal R) (hm : 𝔪.IsMaximal),
        letI := hm.isPrime
        let : IsDomain (Localization.AtPrime 𝔪) :=
          IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
        IsDiscreteValuationRing (Localization.AtPrime 𝔪)) :
    ∃ hd : IsDomain S, letI := hd
      IsField S ∨ ∀ (𝔫 : Ideal S) (hm : 𝔫.IsMaximal),
        letI := hm.isPrime
        let : IsDomain (Localization.AtPrime 𝔫) :=
          IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔫.primeCompl_le_nonZeroDivisors
        IsDiscreteValuationRing (Localization.AtPrime 𝔫) := by
  obtain ⟨hdom, hp⟩ := h
  have hdomS : IsDomain S := φ.isDomain_iff.mp hdom
  refine ⟨hdomS, ?_⟩
  rcases hp with hfield | hloc
  · exact Or.inl (MulEquiv.isField hfield φ.symm.toMulEquiv)
  · refine Or.inr fun 𝔫 h𝔫 => ?_
    let := h𝔫.isPrime
    have h𝔪 : (Ideal.comap (φ : R →+* S) 𝔫).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ φ.surjective
    let := h𝔪.isPrime
    let : IsDomain (Localization.AtPrime (Ideal.comap (φ : R →+* S) 𝔫)) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _
        (Ideal.comap (φ : R →+* S) 𝔫).primeCompl_le_nonZeroDivisors
    let : IsDomain (Localization.AtPrime 𝔫) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔫.primeCompl_le_nonZeroDivisors
    have hdvr := hloc _ h𝔪
    let e : Localization.AtPrime (Ideal.comap (φ : R →+* S) 𝔫) ≃+* Localization.AtPrime 𝔫 :=
      IsLocalization.ringEquivOfRingEquiv _ _ φ (map_primeCompl_comap φ 𝔫)
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e

/-- `P153` is invariant under `ULift`. -/
theorem P153.ulift_iff : RingPropertyULifts.{v, w} P153 P153 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P153.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P153.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
