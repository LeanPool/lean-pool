/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Height
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000130 -/

@[expose] public section

namespace DartLean

/-- DART's three Krull-domain conditions, spelled out for a commutative domain `R`:

1. the localization at every height-one prime is a discrete valuation ring;
2. `R` is the intersection of those valuation rings inside its field of fractions —
   stated elementwise: an `x : FractionRing R` that can be written, for *every* height-one
   prime `P`, as a fraction `a / s` with `s ∉ P` (i.e. `x` lies in the subring
   `R_P ⊆ FractionRing R`) already lies in `R`. The reverse inclusion `R ⊆ ⋂ R_P` is
   automatic, so this one implication is the whole content of "`R = ⋂ R_P`";
3. every nonzero element of `R` lies in only finitely many height-one primes.

"Height one" is Mathlib's `Ideal.height` (`= 1 : ℕ∞`). -/
def IsKrullDomainPred (R : Type*) [CommRing R] [IsDomain R] : Prop :=
  (∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 →
      IsDiscreteValuationRing (Localization.AtPrime P)) ∧
  (∀ x : FractionRing R,
      (∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 → ∃ a s : R, s ∉ P ∧
        x * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) a) →
      ∃ r : R, algebraMap R (FractionRing R) r = x) ∧
  (∀ r : R, r ≠ 0 → {P : Ideal R | P.IsPrime ∧ P.height = 1 ∧ r ∈ P}.Finite)

/-- The three Krull conditions transfer along a ring isomorphism: heights are preserved by
`RingEquiv.height_comap`/`height_map`, `φ` carries `P.primeCompl` onto `(P.map φ).primeCompl`
so the localizations at corresponding primes are isomorphic, and the fraction fields are
isomorphic compatibly with `φ` via `IsFractionRing.ringEquivOfRingEquiv`. -/
theorem IsKrullDomainPred.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsDomain R]
    [IsDomain S] (φ : R ≃+* S) (h : IsKrullDomainPred R) : IsKrullDomainPred S := by
  obtain ⟨hdvr, hint, hfin⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · -- 1) localizations at height-one primes are DVRs
    intro Q hQ hht
    have : Q.IsPrime := hQ
    have hPp : (Q.comap (φ : R →+* S)).IsPrime := Q.comap_isPrime (φ : R →+* S)
    have hht' : (Q.comap (φ : R →+* S)).height = 1 := by
      rw [RingEquiv.height_comap φ Q]; exact hht
    have := hdvr _ hPp hht'
    have hmap : Submonoid.map (φ : R →* S) (Ideal.primeCompl (Q.comap (φ : R →+* S))) =
        Ideal.primeCompl Q := by
      ext x
      simp only [Ideal.primeCompl, Submonoid.mem_map, Submonoid.mem_mk, Subsemigroup.mem_mk,
        Set.mem_compl_iff, SetLike.mem_coe, Ideal.mem_comap]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨φ.symm x, by simpa using hx, by simp⟩⟩
    let ε : Localization.AtPrime (Q.comap (φ : R →+* S)) ≃+* Localization.AtPrime Q :=
      IsLocalization.ringEquivOfRingEquiv _ _ φ hmap
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing ε
  · -- 2) `S` is the intersection of those valuation rings in its fraction field
    intro x hx
    let e : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv φ
    have he : ∀ a : R, e (algebraMap R (FractionRing R) a) = algebraMap S (FractionRing S) (φ a) :=
      fun a ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap φ a
    have he' : ∀ b : S,
        e.symm (algebraMap S (FractionRing S) b) = algebraMap R (FractionRing R) (φ.symm b) := by
      intro b
      apply e.injective
      rw [e.apply_symm_apply, he, φ.apply_symm_apply]
    have hy : ∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 → ∃ a s : R, s ∉ P ∧
        e.symm x * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) a := by
      intro P hP hht
      have : P.IsPrime := hP
      let _ : P.IsPrime := hP
      have hQp : (P.map (φ : R →+* S)).IsPrime := inferInstance
      have hht' : (P.map (φ : R →+* S)).height = 1 := by
        rw [RingEquiv.height_map φ P]; exact hht
      obtain ⟨a, s, hs, hEq⟩ := hx _ hQp hht'
      refine ⟨φ.symm a, φ.symm s, ?_, ?_⟩
      · intro hmem
        apply hs
        rw [← φ.apply_symm_apply s]
        exact Ideal.mem_map_of_mem (φ : R →+* S) hmem
      · have := congrArg e.symm hEq
        rwa [map_mul, he', he'] at this
    obtain ⟨r, hr⟩ := hint _ hy
    refine ⟨φ r, ?_⟩
    have := congrArg e hr
    rwa [he, e.apply_symm_apply] at this
  · -- 3) every nonzero element lies in only finitely many height-one primes
    intro r hr
    have hr' : φ.symm r ≠ 0 := by simpa using hr
    refine Set.Finite.subset ((hfin _ hr').image (Ideal.map φ)) ?_
    rintro Q ⟨hQp, hQh, hQr⟩
    have : Q.IsPrime := hQp
    refine ⟨Q.comap (φ : R →+* S), ⟨Q.comap_isPrime (φ : R →+* S), ?_, ?_⟩, ?_⟩
    · rw [RingEquiv.height_comap]; exact hQh
    · change φ (φ.symm r) ∈ Q
      rw [φ.apply_symm_apply]
      exact hQr
    · exact Ideal.map_comap_of_surjective (φ : R →+* S) φ.surjective Q

/-- `PROP_000130`, "Krull domain". DART marks it `commutative_only` and `symmetric`, so
commutativity is wrapped existentially and symmetry comes from
`SymmetricRingProperty.ofCommRingProperty`. -/
@[dart_property]
def P130 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∃ _ : IsDomain R, IsKrullDomainPred R)
  (fun {R S} _ _ φ ⟨hdom, hK⟩ ↦ by
    have hdomS : IsDomain S := φ.isDomain_iff.mp hdom
    exact ⟨hdomS, IsKrullDomainPred.of_ringEquiv φ hK⟩)

section

universe v w

theorem P130.ulift_iff : RingPropertyULifts.{v, w} P130 P130 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hdom, hK⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hdomR : IsDomain R := ULift.ringEquiv.isDomain_iff.mp hdom
    exact ⟨hcommR, hdomR, IsKrullDomainPred.of_ringEquiv ULift.ringEquiv hK⟩
  · rintro ⟨hcomm, hdom, hK⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hdomU : IsDomain (ULift.{w} R) := ULift.ringEquiv.symm.isDomain_iff.mp hdom
    exact ⟨hcommU, hdomU, IsKrullDomainPred.of_ringEquiv ULift.ringEquiv.symm hK⟩

end

end DartLean
