/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Database of Ring Theory property 000145 -/

@[expose] public section

namespace DartLean

/-- `PROP_000145`, "Goldman domain" (a.k.a. G-domain): a commutative domain `R` whose field of
fractions `K` satisfies `K = R[u⁻¹]` for some nonzero `u ∈ R`.

`K = R[u⁻¹]` is exactly "`K` is the localization of `R` away from `u`", i.e.
`IsLocalization.Away u K` for `K := FractionRing R` — `FractionRing R` already carries
`IsFractionRing R (FractionRing R)`, so the statement says the *field of fractions* is
`R` localized at the powers of `u`, matching DART's definition literally.

DART marks this `commutative_only`, so commutativity is wrapped existentially and the
property is symmetric via `SymmetricRingProperty.ofIsMulCommutative`. -/
@[dart_property]
def P145 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∃ _ : IsDomain R, ∃ u : R, u ≠ 0 ∧ IsLocalization.Away u (FractionRing R))
  (fun {R S} _ _ φ h ↦ by
    obtain ⟨hdom, u, hu, hloc⟩ := h
    have hdomS : IsDomain S := φ.isDomain_iff.mp hdom
    have huS : φ u ≠ 0 := by simpa using hu
    refine ⟨hdomS, φ u, huS, ?_⟩
    -- The induced isomorphism of the two fraction fields.
    let e : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv φ
    have he : ∀ a : R, e (algebraMap R (FractionRing R) a) = algebraMap S (FractionRing S) (φ a) :=
      fun a ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap φ a
    refine (isLocalization_iff (Submonoid.powers (φ u)) (FractionRing S)).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      exact IsLocalization.map_units (M := nonZeroDivisors S) (FractionRing S)
        ⟨_, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n huS)⟩
    · intro z
      obtain ⟨⟨x, m, n, rfl⟩, hxm⟩ :=
        IsLocalization.surj (M := Submonoid.powers u) (S := FractionRing R) (e.symm z)
      refine ⟨⟨φ x, (φ u) ^ n, n, rfl⟩, ?_⟩
      have := congrArg e hxm
      rwa [map_mul, e.apply_symm_apply, he, he, map_pow] at this
    · intro x y hxy
      exact ⟨1, by rw [IsFractionRing.injective S (FractionRing S) hxy]⟩)

section

universe v w

/-- Heterogeneous transfer of `P145`'s predicate (Goldman domain) along a ring isomorphism of
commutative rings (same argument as `P145.well_defined`, without pinning `R` and `S` to a
shared universe). -/
theorem P145.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : ∃ _ : IsDomain R, ∃ u : R, u ≠ 0 ∧ IsLocalization.Away u (FractionRing R)) :
    ∃ _ : IsDomain S, ∃ u : S, u ≠ 0 ∧ IsLocalization.Away u (FractionRing S) := by
  obtain ⟨hdom, u, hu, hloc⟩ := h
  have hdomS : IsDomain S := φ.isDomain_iff.mp hdom
  have huS : φ u ≠ 0 := by simpa using hu
  refine ⟨hdomS, φ u, huS, ?_⟩
  let e : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv φ
  have he : ∀ a : R, e (algebraMap R (FractionRing R) a) = algebraMap S (FractionRing S) (φ a) :=
    fun a ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap φ a
  refine (isLocalization_iff (Submonoid.powers (φ u)) (FractionRing S)).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    exact IsLocalization.map_units (M := nonZeroDivisors S) (FractionRing S)
      ⟨_, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n huS)⟩
  · intro z
    obtain ⟨⟨x, m, n, rfl⟩, hxm⟩ :=
      IsLocalization.surj (M := Submonoid.powers u) (S := FractionRing R) (e.symm z)
    refine ⟨⟨φ x, (φ u) ^ n, n, rfl⟩, ?_⟩
    have := congrArg e hxm
    rwa [map_mul, e.apply_symm_apply, he, he, map_pow] at this
  · intro x y hxy
    exact ⟨1, by rw [IsFractionRing.injective S (FractionRing S) hxy]⟩

/-- `P145` is invariant under `ULift`. -/
theorem P145.ulift_iff : RingPropertyULifts.{v, w} P145 P145 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P145.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P145.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
