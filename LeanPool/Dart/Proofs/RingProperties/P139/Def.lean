/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P138.Def -- `japanese_of_ringEquiv`
public import LeanPool.Dart.Proofs.RingProperties.P132.Def -- generic `Algebra.FiniteType` universe helpers

/-! # Database of Ring Theory property 000139 -/

@[expose] public section

namespace DartLean

universe u

/-- `PROP_000139` — **universally Japanese**: every finitely generated integral domain over `R`
is Japanese (N-2, `PROP_000138`).

"Finitely generated ... over `R`" is `Algebra.FiniteType R A`, and "integral domain" is
`IsDomain A`.  As in `P134`, the algebra `A` is quantified over `Type u`, the universe of `R`
itself; this is no loss of generality, since every finite-type `R`-algebra is `R`-isomorphic to
a quotient of `MvPolynomial (Fin n) R : Type u`.

Note that `P138.IsJapanese A` is a condition on the ring `A` alone — it does not mention `R` —
so `well_defined` only has to move the `Algebra.FiniteType` hypothesis across `φ`, which it
does by restricting scalars along the surjective ring hom `φ` (exactly as in `P134`).

DART marks this property `commutative_only` and `symmetric`, so commutativity is wrapped
existentially via `IsMulCommutative.instCommRing` and symmetry comes from
`SymmetricRingProperty.ofIsMulCommutative`. -/
@[dart_property]
def P139 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ ∀ (A : Type u) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsDomain A →
      P138.IsJapanese A)
  (fun {R S} _ _ φ hJ ↦ by
    intro A _ _ hft hdom
    -- Restrict scalars along `φ : R ≃+* S`: an `S`-algebra becomes an `R`-algebra, and finite
    -- type is preserved because `φ` is (in particular) a surjective ring hom.
    let : Algebra R S := (φ : R →+* S).toAlgebra
    let : Algebra R A := ((algebraMap S A).comp (φ : R →+* S)).toAlgebra
    have hRS : Algebra.FiniteType R S :=
      RingHom.FiniteType.of_surjective (φ : R →+* S) φ.surjective
    have : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
    exact hJ A (Algebra.FiniteType.trans hRS hft) hdom)

section

universe a b v w

/-- Universe-heterogeneous transport of `P138.IsJapanese` along a ring isomorphism. -/
theorem P138.IsJapanese.of_ringEquiv' {A : Type a} {B : Type b} [CommRing A] [CommRing B]
    (φ : A ≃+* B) (h : P138.IsJapanese A) : P138.IsJapanese B :=
  fun L _ _ _ _ hfd => japanese_of_ringEquiv φ h L hfd

/-- "Shrink" direction, same shape as `P132_mp`. -/
theorem P139_mp {R : Type v} [CommRing R]
    (hbig : ∀ (A : Type (max v w)) [CommRing A] [Algebra (ULift.{w} R) A],
      Algebra.FiniteType (ULift.{w} R) A → IsDomain A → P138.IsJapanese A) :
    ∀ (A : Type v) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsDomain A →
      P138.IsJapanese A := by
  intro A _ _ hftA hdom
  let _ : Algebra (ULift.{w} R) A := ((algebraMap R A).comp ULift.ringEquiv.toRingHom).toAlgebra
  have hftA' : Algebra.FiniteType (ULift.{w} R) A :=
    restrictScalars_finiteType ULift.ringEquiv hftA
  obtain ⟨_, hftUA, ⟨e⟩⟩ := algebra_ulift_finiteType (R := ULift.{w} R) (A := A) hftA'
  have hdomU : IsDomain (ULift.{w} A) := (e : A ≃+* ULift.{w} A).isDomain_iff.mp hdom
  exact (hbig (ULift.{w} A) hftUA hdomU).of_ringEquiv' (e : A ≃+* ULift.{w} A).symm

/-- "Grow" direction, same shape as `P132_mpr`. -/
theorem P139_mpr {R : Type v} [CommRing R]
    (hsmall : ∀ (A : Type v) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsDomain A →
      P138.IsJapanese A) :
    ∀ (A : Type (max v w)) [CommRing A] [Algebra (ULift.{w} R) A],
      Algebra.FiniteType (ULift.{w} R) A → IsDomain A → P138.IsJapanese A := by
  intro A' _ _ hftA' hdom
  let _ : Algebra R A' :=
    ((algebraMap (ULift.{w} R) A').comp ULift.ringEquiv.symm.toRingHom).toAlgebra
  have hftA'2 : Algebra.FiniteType R A' := restrictScalars_finiteType ULift.ringEquiv.symm hftA'
  obtain ⟨A'', _, _, hftA'', ⟨e⟩⟩ := finiteType_reduce_to_base_universe hftA'2
  have hdom'' : IsDomain A'' := (e : A'' ≃+* A').isDomain_iff.mpr hdom
  exact (hsmall A'' hftA'' hdom'').of_ringEquiv' (e : A'' ≃+* A')

/-- `P139` is invariant under `ULift`. -/
theorem P139.ulift_iff : RingPropertyULifts.{v, w} P139 P139 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, P139_mp hpred⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, P139_mpr hpred⟩

end

end DartLean
