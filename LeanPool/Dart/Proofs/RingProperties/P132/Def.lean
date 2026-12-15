/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P131.Def -- IsCatenaryOrder

/-! # Database of Ring Theory property 000132 -/

@[expose] public section

namespace DartLean

universe u

/-- **Universally catenary**: every finitely generated `R`-algebra is catenary
(`PROP_000132`, defined in DART purely in terms of `PROP_000131`).

"Catenary" is `IsCatenaryOrder (PrimeSpectrum A)`, exactly `P131`'s predicate (DART's wording
of `PROP_000131` read literally; see `DartLean/Slop/RingProperties/P131/Def.lean`).

"Finitely generated algebra" is `Algebra.FiniteType R A`, and `A` ranges over the same universe
as `R` (every finitely generated `R`-algebra is a quotient of some `MvPolynomial (Fin n) R`,
which lives there).

This predicate is shared with `P136` (excellent), whose second conjunct is exactly universal
catenarity — that is what makes `LOG_000357` definitional here, as it is in DART. -/
def IsUniversallyCatenaryRing (R : Type u) [CommRing R] : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A], Algebra.FiniteType R A →
    IsCatenaryOrder (PrimeSpectrum A)

/-- Universal catenarity transports along a ring isomorphism: `IsCatenaryOrder (PrimeSpectrum A)`
is a condition on `A` alone, so only the `Algebra.FiniteType` hypothesis has to move across `φ`,
which it does by restricting scalars along the surjective ring hom `φ`. -/
theorem IsUniversallyCatenaryRing.of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (φ : R ≃+* S) (hR : IsUniversallyCatenaryRing R) : IsUniversallyCatenaryRing S := by
  intro A _ _ hft
  -- View `A` as an `R`-algebra by restricting scalars along `φ : R ≃+* S`.
  let : Algebra R S := (φ : R →+* S).toAlgebra
  let : Algebra R A := ((algebraMap S A).comp (φ : R →+* S)).toAlgebra
  have htower : IsScalarTower R S A :=
    IsScalarTower.of_algebraMap_eq fun r => by
      rw [show (algebraMap R A) = (algebraMap S A).comp (φ : R →+* S) from
        (RingHom.algebraMap_toAlgebra _).symm]
      rfl
  have hRS : Algebra.FiniteType R S := RingHom.FiniteType.of_surjective _ φ.surjective
  exact hR A (hRS.trans hft)

/-- `PROP_000132` — **universally catenary**.

DART marks this property `commutative_only`, so commutativity is wrapped existentially via
`SymmetricRingProperty.ofCommRingProperty`. -/
@[dart_property]
def P132 : SymmetricRingProperty.{u} := .ofCommRingProperty
  IsUniversallyCatenaryRing
  (fun φ hR ↦ hR.of_ringEquiv φ)

section

universe v w

/-- Any `S`-algebra that is finite type over a *sub*ring `R : Type v` (via a ring hom `R → S`)
"lives in `R`'s own universe up to `R`-algebra isomorphism": it is a quotient of
`MvPolynomial (Fin n) R`, which is `Type v`. This is the "shrink an arbitrary-universe witness
algebra down to the base ring's universe" half of `IsUniversallyCatenaryRing`'s (and `IsJ2`'s)
universe-invariance, matching the "no loss of generality" remark already in `P132`'s docstring. -/
theorem finiteType_reduce_to_base_universe {R : Type v} [CommRing R] {S : Type*} [CommRing S]
    [Algebra R S] (hft : Algebra.FiniteType R S) :
    ∃ (A : Type v) (_ : CommRing A) (_ : Algebra R A),
      Algebra.FiniteType R A ∧ Nonempty (A ≃ₐ[R] S) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  have : Algebra.FiniteType R (MvPolynomial (Fin n) R) := inferInstance
  refine ⟨MvPolynomial (Fin n) R ⧸ RingHom.ker (f : MvPolynomial (Fin n) R →+* S), inferInstance,
    inferInstance, ?_, ⟨Ideal.quotientKerAlgEquivOfSurjective hf⟩⟩
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R _)
    (Ideal.Quotient.mkₐ_surjective R _)

/-- Restricting scalars along a (bijective) ring isomorphism `φ : R ≃+* S` preserves finite type,
with `A` kept at whatever universe it already lives in (unlike `Algebra.FiniteType.trans`'s usual
packaging, which is what this unwinds to via the scalar tower `R → S → A`). -/
theorem restrictScalars_finiteType {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    {A : Type*} [CommRing A] [Algebra S A] (hft : Algebra.FiniteType S A) :
    let _ : Algebra R A := ((algebraMap S A).comp φ.toRingHom).toAlgebra
    Algebra.FiniteType R A := by
  let _ : Algebra R S := φ.toRingHom.toAlgebra
  let _ : Algebra R A := ((algebraMap S A).comp φ.toRingHom).toAlgebra
  have htower : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun r => by
    rw [show (algebraMap R A) = (algebraMap S A).comp φ.toRingHom from
      (RingHom.algebraMap_toAlgebra _).symm]
    rfl
  have hRS : Algebra.FiniteType R S := RingHom.FiniteType.of_surjective φ.toRingHom φ.surjective
  exact hRS.trans hft

/-- `ULift` of an `R`-algebra `A` is again finite type over `R`, `R`-algebra isomorphic to `A`. -/
theorem algebra_ulift_finiteType {R : Type*} {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (h : Algebra.FiniteType R A) :
    ∃ _ : Algebra R (ULift.{w} A), Algebra.FiniteType R (ULift.{w} A) ∧
      Nonempty (A ≃ₐ[R] ULift.{w} A) := by
  let f : A ≃+* ULift.{w} A := ULift.ringEquiv.symm
  let _ : Algebra R (ULift.{w} A) := (f.toRingHom.comp (algebraMap R A)).toAlgebra
  have hcomm : ∀ x : R, f (algebraMap R A x) = algebraMap R (ULift.{w} A) x := fun x => by
    rw [RingHom.algebraMap_toAlgebra]; rfl
  let e : A ≃ₐ[R] ULift.{w} A := AlgEquiv.ofRingEquiv hcomm
  exact ⟨‹_›, Algebra.FiniteType.equiv h e, ⟨e⟩⟩

/-- "Shrink" direction: universal catenarity of `ULift.{w} R` (quantified over `Type (max v w)`
algebras) gives universal catenarity of `R` itself (quantified over its own `Type v` algebras).
For a small `R`-algebra `A`, restrict scalars to view `A` as a `ULift.{w} R`-algebra, `ULift`-wrap
it up to the bigger universe, apply the hypothesis, and transport the conclusion back down along
the resulting ring isomorphism. -/
theorem P132_mp {R : Type v} [CommRing R]
    (hbig : IsUniversallyCatenaryRing.{max v w} (ULift.{w} R)) :
    IsUniversallyCatenaryRing.{v} R := by
  intro A _ _ hftA
  let _ : Algebra (ULift.{w} R) A := ((algebraMap R A).comp ULift.ringEquiv.toRingHom).toAlgebra
  have hftA' : Algebra.FiniteType (ULift.{w} R) A :=
    restrictScalars_finiteType ULift.ringEquiv hftA
  obtain ⟨_, hftUA, ⟨e⟩⟩ := algebra_ulift_finiteType (R := ULift.{w} R) (A := A) hftA'
  have hcat : IsCatenaryOrder (PrimeSpectrum (ULift.{w} A)) := hbig (ULift.{w} A) hftUA
  exact IsCatenaryOrder.of_orderIso (PrimeSpectrum.comapEquiv (e : A ≃+* ULift.{w} A)).symm hcat

/-- "Grow" direction: universal catenarity of `R` (quantified over its own `Type v` algebras)
gives universal catenarity of `ULift.{w} R` (quantified over the bigger `Type (max v w)`).
For a big `ULift.{w} R`-algebra `A'`, restrict scalars down to `R`, shrink `A'` to an
`R`-algebra-isomorphic copy `A''` in `R`'s own universe via `finiteType_reduce_to_base_universe`,
apply the small-universe hypothesis, and transport the conclusion back up. -/
theorem P132_mpr {R : Type v} [CommRing R]
    (hsmall : IsUniversallyCatenaryRing.{v} R) :
    IsUniversallyCatenaryRing.{max v w} (ULift.{w} R) := by
  intro A' _ _ hftA'
  let _ : Algebra R A' :=
    ((algebraMap (ULift.{w} R) A').comp ULift.ringEquiv.symm.toRingHom).toAlgebra
  have hftA'2 : Algebra.FiniteType R A' := restrictScalars_finiteType ULift.ringEquiv.symm hftA'
  obtain ⟨A'', _, _, hftA'', ⟨e⟩⟩ := finiteType_reduce_to_base_universe hftA'2
  have hcat : IsCatenaryOrder (PrimeSpectrum A'') := hsmall A'' hftA''
  exact IsCatenaryOrder.of_orderIso (PrimeSpectrum.comapEquiv (e : A'' ≃+* A')) hcat

theorem P132.ulift_iff : RingPropertyULifts.{v, w} P132 P132 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, P132_mp hpred⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, P132_mpr hpred⟩

end

end DartLean
