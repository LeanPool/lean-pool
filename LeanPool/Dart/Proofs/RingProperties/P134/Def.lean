/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P141.Def
public import LeanPool.Dart.Proofs.RingProperties.P132.Def -- generic `Algebra.FiniteType` universe helpers

/-! # Database of Ring Theory property 000134 -/

@[expose] public section

universe u

namespace DartLean

/-- The **J-2** condition (`PROP_000134`): for every finitely generated `R`-algebra `A`, the
singular points of `Spec A` form a closed subset.

"Singular point" is the complement of "regular point": `(regularLocus A)ᶜ`, where
`regularLocus` (defined with `P141`) is the set of primes `p` of `A` with `A_p` a regular local
ring.  Note `IsClosed (regularLocus A)ᶜ ↔ IsOpen (regularLocus A)`, so this says exactly that
every finite-type `R`-algebra is J-1 (`P141`), which is the usual EGA/Stacks formulation.

"Finitely generated `R`-algebra" is `Algebra.FiniteType R A`.  The algebra `A` is quantified
over `Type u`, the universe of `R` itself; this is no loss of generality, since every
finite-type `R`-algebra is `R`-isomorphic to a quotient of `MvPolynomial (Fin n) R : Type u`,
and both `Algebra.FiniteType` and `regularLocus`-closedness transfer along an `R`-algebra
isomorphism.

DART's definition, like the classical one, is normally taken with `R` Noetherian in the
background; we state it literally, without a Noetherian hypothesis. -/
def IsJ2 (R : Type u) [CommRing R] : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A], Algebra.FiniteType R A →
    IsClosed (regularLocus A)ᶜ

/-- J-2 is invariant under a ring isomorphism: restrict scalars along `φ : R ≃+* S`, under which
an `S`-algebra becomes an `R`-algebra and finite type is preserved because `φ` is (in particular)
a surjective ring hom. -/
theorem IsJ2.of_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : IsJ2 R) : IsJ2 S := by
  intro A _ _ hft
  let : Algebra R S := (φ : R →+* S).toAlgebra
  let : Algebra R A := ((algebraMap S A).comp (φ : R →+* S)).toAlgebra
  have hRS : Algebra.FiniteType R S :=
    RingHom.FiniteType.of_surjective (φ : R →+* S) φ.surjective
  have : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  exact h A (Algebra.FiniteType.trans hRS hft)

/-- `PROP_000134` — **J-2**: for every finitely generated `R`-algebra `A`, the singular points
of `Spec A` form a closed subset.  See `IsJ2` for the statement and the conventions it fixes. -/
@[dart_property]
def P134 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ IsJ2 R)
  (fun {_ _} _ _ φ h ↦ h.of_ringEquiv φ)

section

universe v w

/-- The "singular locus is closed" predicate transports along a ring isomorphism, exactly like
`regularLocus_eq_preimage` (`P141`'s own transport lemma) but phrased for the complement, and
via continuity of `PrimeSpectrum.comap` rather than an order isomorphism. -/
theorem regularLocus_compl_transfer {A B : Type*} [CommRing A] [CommRing B] (φ : A ≃+* B)
    (h : IsClosed (regularLocus A)ᶜ) : IsClosed (regularLocus B)ᶜ := by
  rw [regularLocus_eq_preimage φ, ← Set.preimage_compl]
  exact h.preimage (PrimeSpectrum.continuous_comap (φ : A →+* B))

/-- "Shrink" direction, identical in shape to `P132_mp`: reuses the generic
`Algebra.FiniteType`-universe-swap infrastructure from `P132/Def.lean`. -/
theorem P134_mp {R : Type v} [CommRing R] (hbig : IsJ2.{max v w} (ULift.{w} R)) :
    IsJ2.{v} R := by
  intro A _ _ hftA
  let _ : Algebra (ULift.{w} R) A := ((algebraMap R A).comp ULift.ringEquiv.toRingHom).toAlgebra
  have hftA' : Algebra.FiniteType (ULift.{w} R) A :=
    restrictScalars_finiteType ULift.ringEquiv hftA
  obtain ⟨_, hftUA, ⟨e⟩⟩ := algebra_ulift_finiteType (R := ULift.{w} R) (A := A) hftA'
  have hclosed : IsClosed (regularLocus (ULift.{w} A))ᶜ := hbig (ULift.{w} A) hftUA
  exact regularLocus_compl_transfer (e : A ≃+* ULift.{w} A).symm hclosed

/-- "Grow" direction, identical in shape to `P132_mpr`. -/
theorem P134_mpr {R : Type v} [CommRing R] (hsmall : IsJ2.{v} R) :
    IsJ2.{max v w} (ULift.{w} R) := by
  intro A' _ _ hftA'
  let _ : Algebra R A' :=
    ((algebraMap (ULift.{w} R) A').comp ULift.ringEquiv.symm.toRingHom).toAlgebra
  have hftA'2 : Algebra.FiniteType R A' := restrictScalars_finiteType ULift.ringEquiv.symm hftA'
  obtain ⟨A'', _, _, hftA'', ⟨e⟩⟩ := finiteType_reduce_to_base_universe hftA'2
  have hclosed : IsClosed (regularLocus A'')ᶜ := hsmall A'' hftA''
  exact regularLocus_compl_transfer (e : A'' ≃+* A') hclosed

theorem P134.ulift_iff : RingPropertyULifts.{v, w} P134 P134 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, P134_mp hpred⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, P134_mpr hpred⟩

end

end DartLean
