/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import TauCeti.RingTheory.RegularLocalRing.Locus

/-! # Database of Ring Theory property 000141 -/

@[expose] public section

namespace DartLean

/-- The *regular locus* of `Spec R`: the set of primes `p` at which the localization `R_p` is a
regular local ring.  (Stacks 00P0 calls this `Reg(X)` for `X = Spec R`.)

Note that `IsRegularLocalRing` bundles `IsNoetherianRing`, so for a non-Noetherian `R` this set
is exactly the set of primes with Noetherian *and* regular localization; over a Noetherian `R`
(the setting in which J-0/J-1/J-2 are classically stated) that is the usual notion. -/
def regularLocus (R : Type*) [CommRing R] : Set (PrimeSpectrum R) :=
  {p | IsRegularLocalRing (Localization.AtPrime p.asIdeal)}

/-- Our `regularLocus` is TauCeti's. -/
theorem regularLocus_eq_tauCeti (R : Type*) [CommRing R] :
    regularLocus R = TauCeti.Excellence.regularLocus R :=
  Set.ext fun _ ↦ TauCeti.Excellence.mem_regularLocus.symm

/-- The regular locus transports along a ring isomorphism as a preimage under `comap`: being a
regular point is invariant under a ring isomorphism. -/
theorem regularLocus_eq_preimage {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S) :
    regularLocus S = PrimeSpectrum.comap (φ : R →+* S) ⁻¹' regularLocus R := by
  rw [regularLocus_eq_tauCeti, regularLocus_eq_tauCeti]
  exact (TauCeti.Excellence.regularLocus_ringEquiv φ).symm

/-- `PROP_000141` — **J-1**: the set of regular points of `Spec R` is open. -/
@[dart_property]
def P141 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsOpen (regularLocus R))
  (fun φ hopen ↦ by
    rw [regularLocus_eq_preimage φ]
    exact hopen.preimage (PrimeSpectrum.continuous_comap _))

section

universe v w

/-- Heterogeneous transfer of `P141`'s predicate (openness of the regular locus) along a ring
isomorphism of commutative rings. -/
theorem P141.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : IsOpen (regularLocus R)) : IsOpen (regularLocus S) := by
  rw [regularLocus_eq_preimage φ]
  exact h.preimage (PrimeSpectrum.continuous_comap _)

/-- `P141` is invariant under `ULift`. -/
theorem P141.ulift_iff : RingPropertyULifts.{v, w} P141 P141 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P141.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P141.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
