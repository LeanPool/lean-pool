/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Completion.AdicCompletion
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-!
### Normal rings

Mathlib has `IsIntegrallyClosed` (integrally closed in its total ring of fractions) but no *normal
ring* predicate; its own module docstring for
    `Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean`
records the gap explicitly, noting that "a normal ring means that localizations at all prime ideals
are normal domains", that this implies `IsIntegrallyClosed`, and that the converse needs extra
hypotheses (reduced + finitely many minimal primes). So the Stacks-project definition
([Stacks 00GV](https://stacks.math.columbia.edu/tag/00GV)) is spelled out here.
-/

@[expose] public section

universe u

namespace DartLean



/-- A commutative ring is *normal* when its localization at every prime ideal is a normal domain,
i.e. an integrally closed domain ([Stacks 00GV](https://stacks.math.columbia.edu/tag/00GV)).

This is strictly stronger than Mathlib's `IsIntegrallyClosed` in general (they agree for reduced
rings with finitely many minimal primes, [Stacks 030C](https://stacks.math.columbia.edu/tag/030C)),
and it is the notion DART's "normal ring" refers to. -/
def IsNormalRing (A : Type u) [CommRing A] : Prop :=
  ∀ (p : Ideal A) (_hp : p.IsPrime),
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)

/-- Normality of a ring transfers along a ring isomorphism. -/
theorem IsNormalRing.of_ringEquiv' {A B : Type*} [CommRing A] [CommRing B] (ψ : A ≃+* B)
    (h : IsNormalRing A) : IsNormalRing B := by
  intro q hq
  have hp : (Ideal.comap (ψ : A →+* B) q).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨hdom, hic⟩ := h (Ideal.comap (ψ : A →+* B) q) hp
  let e : Localization.AtPrime (Ideal.comap (ψ : A →+* B) q) ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (M := (Ideal.comap (ψ : A →+* B) q).primeCompl) _ _ ψ
      (RingEquiv.map_primeCompl_comap_eq ψ q)
  exact ⟨e.isDomain_iff.mp hdom, IsIntegrallyClosed.of_equiv e⟩

/-- DART `PROP_000119` ("analytically normal"): *a local ring whose completion is a normal ring*.

* "Completion" is the `maximalIdeal`-adic completion `AdicCompletion (IsLocalRing.maximalIdeal R) R`
  (as in `P120`; the transport `maximalAdicCompletionCongr` of that completion along a ring
  isomorphism is in `DartLean/Slop/Completion/AdicCompletion.lean` — `AdicCompletion` is
  functorial only in the module argument over a fixed base ring).
* "Normal ring" is `IsNormalRing` above, the Stacks-project definition (every localization at a
  prime is an integrally closed domain). `IsIntegrallyClosed`
  alone is the weaker "integrally closed in the total ring of fractions".

`commutative_only`/`symmetric` are both `true` in DART, so this is a
`SymmetricRingProperty.ofCommRingProperty`.

**Deviations from the usual definition.**

1. *No Noetherian hypothesis.* In the literature "analytically normal" is only defined for
   Noetherian local rings; DART's definition ("a local ring whose completion is a normal ring")
   omits it, and we follow DART literally. As for `P120`, without `m` finitely generated
   `AdicCompletion m R` need not itself be complete, so the predicate is a priori a different
   condition from the classical one off the Noetherian locus. On Noetherian local rings — the only
   place DART asserts this property — the two agree.
2. *"Normal ring" vs. "normal domain".* Most sources define analytically normal as "the completion
   is a normal **domain**" (DART's own `PROP_000127`). The two readings coincide in the intended
   setting: a Noetherian normal local ring is automatically a domain (a Noetherian normal ring is a
   finite product of normal domains, and a local ring has no nontrivial idempotents, so there is a
   single factor). We take DART's literal wording, "normal ring", which is the weaker-looking of
   the two; **we do not prove the equivalence**, so `P119` is a priori weaker than the
   normal-domain reading. -/
@[dart_property]
def P119 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∃ _ : IsLocalRing R, IsNormalRing (AdicCompletion (IsLocalRing.maximalIdeal R) R))
  (fun {R S} _ _ φ ⟨hloc, hnorm⟩ ↦ by
    have hlocS : IsLocalRing S := φ.isLocalRing
    exact ⟨hlocS, IsNormalRing.of_ringEquiv' (maximalAdicCompletionCongr φ) hnorm⟩)

section

universe v w

theorem P119.ulift_iff : RingPropertyULifts.{v, w} P119 P119 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hloc, hnorm⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hlocR : IsLocalRing R := ULift.ringEquiv.isLocalRing
    refine ⟨hcommR, hlocR, ?_⟩
    exact IsNormalRing.of_ringEquiv' (maximalAdicCompletionCongr ULift.ringEquiv) hnorm
  · rintro ⟨hcomm, hloc, hnorm⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hlocU : IsLocalRing (ULift.{w} R) := ULift.ringEquiv.symm.isLocalRing
    refine ⟨hcommU, hlocU, ?_⟩
    exact IsNormalRing.of_ringEquiv' (maximalAdicCompletionCongr ULift.ringEquiv.symm) hnorm

end

end DartLean
