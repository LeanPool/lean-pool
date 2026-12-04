/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000118 -/

@[expose] public section

namespace DartLean

/-- DART's `PROP_000118`, "normal" (`commutative_only`): a commutative ring `R` such that the
localization `R_p` is an integrally closed domain for every prime `p` (Stacks
[037B](https://stacks.math.columbia.edu/tag/037B)).

**A normal ring need not be a domain**, and this is the whole point of the property: `ℤ × ℤ` is
normal (both localizations at primes are localizations of `ℤ`) but has zero divisors. An earlier
version of this file defined `P118` as `IsDomain R ∧ IsIntegrallyClosed R` on the grounds that
"integral closedness is a local property, so this is equivalent to `R` being an integrally closed
domain". That reasoning is wrong — locality of integral closedness says nothing about `R` itself
being a domain — and it made `P118` *literally identical* to `P127` ("normal domain"), which
collapsed `LOG_000326` ("normal domain ↔ domain AND normal") to a tautology and would have made
`LOG_000329` ("commutative AND von Neumann regular ⟹ normal") **false**: a commutative von
Neumann regular ring such as `𝔽₂ × 𝔽₂` is normal but is not a domain.

The condition is spelled out directly over `Localization.AtPrime`. -/
@[dart_property]
def P118 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∀ (p : Ideal R) [p.IsPrime],
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
  (fun {R S} _ _ φ h ↦ by
    intro q hq
    -- Pull `q` back along `φ` and transport `R_(φ⁻¹ q) ≃+* S_q`.
    obtain ⟨hdom, hic⟩ := h (q.comap (φ : R →+* S))
    have hmap : (q.comap (φ : R →+* S)).primeCompl.map φ.toMonoidHom = q.primeCompl := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        refine ⟨φ.symm x, fun hmem ↦ hx ?_, by simp⟩
        simpa using Ideal.mem_comap.mp hmem
    let e : Localization.AtPrime (q.comap (φ : R →+* S)) ≃+* Localization.AtPrime q :=
      IsLocalization.ringEquivOfRingEquiv _ _ φ hmap
    have := hic
    exact ⟨e.toMulEquiv.isDomain_iff.mp hdom, IsIntegrallyClosed.of_equiv e⟩)

section

universe v w

theorem P118_transfer {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    ∀ (q : Ideal S) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  intro q hq
  obtain ⟨hdom, hic⟩ := h (q.comap (φ : R →+* S))
  have hmap : (q.comap (φ : R →+* S)).primeCompl.map φ.toMonoidHom = q.primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨φ.symm x, fun hmem ↦ hx ?_, by simp⟩
      simpa using Ideal.mem_comap.mp hmem
  let e : Localization.AtPrime (q.comap (φ : R →+* S)) ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv _ _ φ hmap
  have := hic
  exact ⟨e.toMulEquiv.isDomain_iff.mp hdom, IsIntegrallyClosed.of_equiv e⟩

theorem P118.ulift_iff : RingPropertyULifts.{v, w} P118 P118 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, P118_transfer ULift.ringEquiv hpred⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, P118_transfer ULift.ringEquiv.symm hpred⟩

end

end DartLean
