/-
Copyright (c) 2026 Yuma Mizuno. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuma Mizuno
-/
module


public import LeanPool.MarkoffModP.BGS.HasseWeil.ExactConstantExtensionFiniteDifferent
public import LeanPool.MarkoffModP.BGS.HasseWeil.ExactConstantExtensionInfinityDifferent
public import LeanPool.MarkoffModP.BGS.HasseWeil.ExactConstantExtensionInfinityPlaceCompatibility
public import LeanPool.MarkoffModP.BGS.HasseWeil.ExactConstantExtensionGenusInvariance
public import LeanPool.MarkoffModP.BGS.HasseWeil.IdealMultiplicityMap
public import LeanPool.MarkoffModP.BGS.HasseWeil.ExactConstantExtensionDifferentRamification

/- Modified for Lean Pool to use definitional equality in the normalization transport. -/

/-!
# Local different coefficients under exact constant extension

The finite and reciprocal-infinity different ideals commute with exact
extension of finite constants.  Since every place in a constant extension
has ramification index one, their multiplicities agree place by place.  This
discharges the local hypothesis of the global different-degree and genus
transport theorems.
-/

@[expose] public section

open scoped Polynomial TensorProduct

namespace BGS.HasseWeil

private theorem normalization_map_injective
    {R B N E : Type*} [CommRing R] [CommRing B] [Field N] [Field E]
    [Algebra R B] [Algebra N E]
    (i : R → N) (j : B → E) (hi : Function.Injective i)
    (hcompat : ∀ x, j (algebraMap R B x) = algebraMap N E (i x)) :
    Function.Injective (algebraMap R B) := by
  exact normalizationAlgebraMap_injective_of_commutes i j hi hcompat


private theorem comap_liesOver_of_commutes
    {A R B C : Type*} [CommRing A] [CommRing R] [CommRing B] [CommRing C]
    [Algebra A C] [Algebra R B]
    (e : C →+* B) (f : A →+* R)
    (hcomp : e.comp (algebraMap A C) = (algebraMap R B).comp f)
    (p : Ideal A) (r : Ideal R) (q : Ideal B) [q.LiesOver r]
    (hbase : r.comap f = p) : (q.comap e).LiesOver p := by
  exact liesOver_comap_of_commuting_ringHoms e f hcomp p r q hbase


noncomputable section

open BGS.CorvajaZannier IsDedekindDomain


variable (C S N : Type*) [Field C] [Field S] [Field N]
  [Fintype C] [Finite S]
  [Algebra (RatFunc C) N] [FiniteDimensional (RatFunc C) N]
  [Algebra.IsSeparable (RatFunc C) N]
  [Algebra C S] [FiniteDimensional C S] [IsGalois C S]

attribute [local instance 10000] exactConstantDifferentCoefficientConstantsDecidableEq
attribute [local instance 10001] exactConstantDifferentCoefficientRatFuncDecidableEq
attribute [local instance] exactConstantDifferentCoefficientBaseConstantAlgebra
  exactConstantDifferentCoefficientBaseConstantTower

@[reducible] private noncomputable def
    exactConstantDifferentCoefficientCanonicalFractionRingAlgebra
    (R : Type*) [CommRing R] :
    Algebra R (FractionRing R) := inferInstance

private theorem exactConstantDifferentCoefficientCanonicalFractionRing
    (R : Type*) [CommRing R] :
    letI := exactConstantDifferentCoefficientCanonicalFractionRingAlgebra R
    IsFractionRing R (FractionRing R) := by
  let := exactConstantDifferentCoefficientCanonicalFractionRingAlgebra R
  infer_instance

private theorem integralClosureAlgEquivRatFuncFiniteOfEq_coe
    {k T : Type*} [Field k] [Field T] [Algebra (RatFunc k) T]
    (a : Algebra k[X] T)
    (h : ratFuncInducedPolynomialAlgebra k T = a)
    (x : letI := a; integralClosure k[X] T) :
    letI := a
    (((integralClosureAlgEquivRatFuncFiniteOfEq k T a h) x :
        RatFuncFiniteIntegralClosure k T) : T) = x := by
  exact integralClosureAlgEquivRatFuncFiniteOfEq_apply_coe a h x

/-- Changing only the presentation of a finite normalization does not change
the multiplicity of its different.  The equivalence here is the equality
transport from a chosen compatible polynomial action to the action induced
by the fixed rational-function-field embedding. -/
private def idealMapMulEquiv {R T : Type*} [CommSemiring R] [CommSemiring T]
    (e : R ≃+* T) : Ideal R ≃* Ideal T where
  toFun I := I.map e
  invFun I := I.map e.symm
  left_inv _ := Ideal.map_of_equiv e
  right_inv _ := Ideal.map_of_equiv e.symm
  map_mul' I J := Ideal.map_mul e I J

private theorem finiteNormalization_multiplicity_map_eq
    {k T : Type*} [Field k] [Field T] [Algebra (RatFunc k) T]
    (a : Algebra k[X] T)
    (h : ratFuncInducedPolynomialAlgebra k T = a)
    (q : letI := a
      IsDedekindDomain.HeightOneSpectrum (integralClosure k[X] T))
    (I : letI := a; Ideal (integralClosure k[X] T)) :
    letI := a
    let e := integralClosureAlgEquivRatFuncFiniteOfEq k T a h
    multiplicity (heightOneSpectrumEquivOfAlgEquiv e q).asIdeal
          (Ideal.map e I) =
      multiplicity q.asIdeal I := by
  dsimp only
  rw [heightOneSpectrumEquivOfAlgEquiv_asIdeal]
  let e := integralClosureAlgEquivRatFuncFiniteOfEq k T a h
  rw [show Ideal.comap e.symm q.asIdeal = Ideal.map e q.asIdeal by
    exact (Ideal.map_comap_of_equiv e.toRingEquiv).symm]
  exact multiplicity_map_eq
    (idealMapMulEquiv e.toRingEquiv)

private theorem finiteNormalization_differentIdeal_eq_map
    {k T : Type*} [Field k] [Field T]
    [Algebra (RatFunc k) T]
    (a : Algebra k[X] T)
    (h : ratFuncInducedPolynomialAlgebra k T = a)
    (hDedekind : letI := a
      IsDedekindDomain (integralClosure k[X] T))
    (hTorsionFree : letI := a
      Module.IsTorsionFree k[X] (integralClosure k[X] T)) :
    letI := a
    letI : IsDedekindDomain (integralClosure k[X] T) := hDedekind
    letI : Module.IsTorsionFree k[X] (integralClosure k[X] T) :=
      hTorsionFree
    letI : IsDedekindDomain (RatFuncFiniteIntegralClosure k T) := by
      subst a
      exact hDedekind
    letI : Module.IsTorsionFree k[X] (RatFuncFiniteIntegralClosure k T) := by
      subst a
      exact hTorsionFree
    let e := integralClosureAlgEquivRatFuncFiniteOfEq k T a h
    differentIdeal k[X] (RatFuncFiniteIntegralClosure k T) =
      Ideal.map e (differentIdeal k[X] (integralClosure k[X] T)) := by
  subst a
  let : IsDedekindDomain (RatFuncFiniteIntegralClosure k T) := hDedekind
  let : Module.IsTorsionFree k[X] (RatFuncFiniteIntegralClosure k T) :=
    hTorsionFree
  dsimp only
  change differentIdeal k[X] (RatFuncFiniteIntegralClosure k T) =
    Ideal.map (AlgEquiv.refl :
      RatFuncFiniteIntegralClosure k T ≃ₐ[k[X]]
        RatFuncFiniteIntegralClosure k T)
      (differentIdeal k[X] (RatFuncFiniteIntegralClosure k T))
  exact (Ideal.map_id _).symm

/-- Ramification indices are unchanged by an equivalence of the upper
Dedekind domains that is linear over the lower Dedekind domain. -/
private theorem ramificationIdx_algEquiv
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [IsDomain R] [IsDedekindDomain A] [IsDedekindDomain B]
    [Algebra R A] [Algebra R B]
    [Module.IsTorsionFree R A] [Module.IsTorsionFree R B]
    (e : A ≃ₐ[R] B) (p : HeightOneSpectrum R)
    (q : HeightOneSpectrum A)
    [q.asIdeal.LiesOver p.asIdeal]
    [(heightOneSpectrumEquivOfAlgEquiv e q).asIdeal.LiesOver p.asIdeal] :
    (heightOneSpectrumEquivOfAlgEquiv e q).asIdeal.ramificationIdx R =
      q.asIdeal.ramificationIdx R := by
  exact ramificationIdx_eq_of_heightOneSpectrum_algEquiv e p q

private theorem different_ne_bot_of_fraction_fields
    (A B K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDedekindDomain B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [Algebra A L] [Algebra K L] [Algebra.IsSeparable K L]
    [IsScalarTower A K L] [Algebra A B] [IsScalarTower A B L]
    [Module.Finite A B] [Module.IsTorsionFree A B] : differentIdeal A B ≠ ⊥ := by
  let : Algebra A (FractionRing A) :=
    exactConstantDifferentCoefficientCanonicalFractionRingAlgebra A
  let : SMul A (FractionRing A) := Algebra.toSMul
  let : IsFractionRing A (FractionRing A) :=
    exactConstantDifferentCoefficientCanonicalFractionRing A
  let : Algebra B (FractionRing B) :=
    exactConstantDifferentCoefficientCanonicalFractionRingAlgebra B
  let : SMul B (FractionRing B) := Algebra.toSMul
  let : IsFractionRing B (FractionRing B) :=
    exactConstantDifferentCoefficientCanonicalFractionRing B
  let : Algebra A (FractionRing B) :=
    RingHom.toAlgebra ((algebraMap B (FractionRing B)).comp (algebraMap A B))
  let : SMul A (FractionRing B) := Algebra.toSMul
  let : IsScalarTower A B (FractionRing B) := IsScalarTower.of_algebraMap_eq' rfl
  let : FaithfulSMul A (FractionRing B) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    change Function.Injective
      ((algebraMap B (FractionRing B)).comp (algebraMap A B))
    exact (IsFractionRing.injective B (FractionRing B)).comp
      (FaithfulSMul.algebraMap_injective A B)
  let : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  let : SMul (FractionRing A) (FractionRing B) := Algebra.toSMul
  let : IsScalarTower A (FractionRing A) (FractionRing B) :=
    FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  let : Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
    refine Algebra.IsSeparable.of_equiv_equiv
      (FractionRing.algEquiv A K).symm.toRingEquiv
      (FractionRing.algEquiv B L).symm.toRingEquiv ?_
    ext z
    exact IsFractionRing.algEquiv_commutes
      (FractionRing.algEquiv A K).symm (FractionRing.algEquiv B L).symm z
  exact differentIdeal_ne_bot


private theorem exactConstantExtension_presented_totalDifferentMultiplicity_eq_finite
    (hExact : algebraicClosure C N =
      (⊥ : IntermediateField C N))
    (q : letI : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N;
      letI : Algebra S[X] (ExactConstantExtension C N S) :=
        bridgeTargetPolynomialAlgebra C S N;
      HeightOneSpectrum
        (integralClosure S[X] (ExactConstantExtension C N S))) :
    letI : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N
    let E := ExactConstantExtension C N S
    let : Field E := exactConstantExtensionField C N S hExact
    let : Algebra (RatFunc C) E :=
      exactConstantExtensionBaseAlgebra C (RatFunc C) N S
    let : SMul (RatFunc C) E := Algebra.toSMul
    let : Module (RatFunc C) E := Algebra.toModule
    let : FiniteDimensional (RatFunc C) E :=
      finiteDimensional_exactConstantExtension_over_baseRatFunc
        C S N hExact
    let : Algebra.IsSeparable (RatFunc C) E :=
      isSeparable_exactConstantExtension_over_baseRatFunc C S N hExact
    let : Algebra (RatFunc S) E :=
      ratFuncExactConstantExtensionAlgebra C S N hExact
    let : SMul (RatFunc S) E := Algebra.toSMul
    let : Module (RatFunc S) E := Algebra.toModule
    let : Algebra S[X] E :=
      constantExtensionTensorPolynomialAlgebra C S N
    let : SMul S[X] E := Algebra.toSMul
    let : Module S[X] E := Algebra.toModule
    let : IsScalarTower S[X] (RatFunc S) E :=
      IsScalarTower.of_algebraMap_eq' (by
        apply DFunLike.ext _ _
        intro p
        change algebraMap S[X] E p =
          ratFuncToExactConstantExtension C S N hExact
            (algebraMap S[X] (RatFunc S) p)
        exact
          (ratFuncToExactConstantExtension_algebraMap C S N hExact p).symm)
    let : FiniteDimensional (RatFunc S) E :=
      finiteDimensional_over_extendedRatFunc C S N hExact
    let : Algebra.IsSeparable (RatFunc S) E :=
      isSeparable_over_extendedRatFunc C S N hExact
    finiteExtensionTotalDifferentEffectiveDivisor S E
        (exactConstantExtensionPresentedUpstairsPlaceEquiv
          C S N hExact (.inl q)) =
      finiteExtensionTotalDifferentEffectiveDivisor C N
        (exactConstantExtensionPresentedDownstairsPlace
          C S N hExact (.inl q)) := by
  intro E model1 model2 model3 model4 model5 model6 model7 model8 model9
    model10 model11 model12 model13 model14 model15
  let : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N
  let : Algebra S[X] (RatFunc S) :=
    inferInstance
  let : IsFractionRing S[X] (RatFunc S) :=
    inferInstance
  let : Module.IsTorsionFree S[X] E :=
    Module.IsTorsionFree.trans_faithfulSMul S[X] (RatFunc S) E
  let : IsDedekindDomain (integralClosure S[X] E) :=
    IsIntegralClosure.isDedekindDomain S[X] (RatFunc S) E
      (integralClosure S[X] E)
  let : Module.IsTorsionFree S[X] (integralClosure S[X] E) :=
    IsIntegralClosure.isTorsionFree S[X] E
  let R2 := RatFuncFiniteIntegralClosure C N
  let B := integralClosure S[X] E
  let : Algebra C[X] (RatFunc C) := inferInstance
  let : IsFractionRing C[X] (RatFunc C) := inferInstance
  let : IsScalarTower C[X] (RatFunc C) N :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsDedekindDomain R2 :=
    IsIntegralClosure.isDedekindDomain C[X] (RatFunc C) N R2
  let : Module.IsTorsionFree C[X] N := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    change Function.Injective
      ((algebraMap (RatFunc C) N).comp
        (algebraMap C[X] (RatFunc C)))
    exact (algebraMap (RatFunc C) N).injective.comp
      (RatFunc.algebraMap_injective C)
  let : Module.IsTorsionFree C[X] R2 :=
    IsIntegralClosure.isTorsionFree C[X] N
  let : Algebra R2 B :=
    exactConstantExtensionFiniteNormalizationAlgebra C S N
  let : SMul R2 B := Algebra.toSMul
  let : Module R2 B := Algebra.toModule
  let : SMul C R2 := Algebra.toSMul
  let : Module C R2 := Algebra.toModule
  let : Module.Free C R2 := Module.Free.of_divisionRing C R2
  let : Module.Flat C R2 := Module.Flat.of_free
  let eNorm : S ⊗[C] R2 ≃+* B :=
    finiteFieldConstantExtensionIntegralClosureRingEquiv C S N
  let : Module.IsTorsionFree R2 B := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    change Function.Injective
      (eNorm.toRingHom.comp
        (Algebra.TensorProduct.includeRight
          (R := C) (A := S) (B := R2)).toRingHom)
    exact eNorm.injective.comp
      (Algebra.TensorProduct.includeRight_injective
        (R := C) (A := S) (B := R2) (algebraMap C S).injective)
  let a : Algebra S[X] E :=
    constantExtensionTensorPolynomialAlgebra C S N
  have hAlgebra : ratFuncInducedPolynomialAlgebra S E = a :=
    ratFuncInducedPolynomialAlgebra_eq S E a
      (ratFuncToExactConstantExtension_algebraMap C S N hExact)
  let : IsDedekindDomain (RatFuncFiniteIntegralClosure S E) := by
    let : Algebra S[X] E := ratFuncInducedPolynomialAlgebra S E
    let : SMul S[X] E := Algebra.toSMul
    let : Module S[X] E := Algebra.toModule
    let : IsScalarTower S[X] (RatFunc S) E :=
      IsScalarTower.of_algebraMap_eq' rfl
    exact IsIntegralClosure.isDedekindDomain S[X] (RatFunc S) E _
  let : Module.IsTorsionFree S[X] (RatFuncFiniteIntegralClosure S E) := by
    let : Algebra S[X] E := ratFuncInducedPolynomialAlgebra S E
    let : SMul S[X] E := Algebra.toSMul
    let : Module S[X] E := Algebra.toModule
    let : IsScalarTower S[X] (RatFunc S) E :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : Module.IsTorsionFree S[X] E :=
      Module.IsTorsionFree.trans_faithfulSMul S[X] (RatFunc S) E
    exact IsIntegralClosure.isTorsionFree S[X] E
  let e := integralClosureAlgEquivRatFuncFiniteOfEq
    S E a hAlgebra
  have hDifferent :
      differentIdeal S[X] (RatFuncFiniteIntegralClosure S E) =
        Ideal.map e
          (differentIdeal S[X] (integralClosure S[X] E)) :=
    finiteNormalization_differentIdeal_eq_map
      a hAlgebra inferInstance inferInstance
  have hUpstairs :
      exactConstantExtensionUpstairsFinitePlace C S N hExact q =
        heightOneSpectrumEquivOfAlgEquiv e q :=
    exactConstantExtensionUpstairsFinitePlace_eq_compatibleNormalizationTransport
      C S N hExact q
  rw [exactConstantExtensionPresentedUpstairsPlaceEquiv_apply]
  simp only [exactConstantExtensionPresentedUpstairsPlace,
    exactConstantExtensionPresentedDownstairsPlace,
    finiteExtensionTotalDifferentEffectiveDivisor_inl]
  rw [hUpstairs, hDifferent]
  rw [finiteNormalization_multiplicity_map_eq
    a hAlgebra q
      (differentIdeal S[X] (integralClosure S[X] E))]
  rw [exactConstantExtension_finiteDifferent_eq_map C S N hExact]
  let P := exactConstantExtensionDownstairsFinitePlace C S N hExact q
  let : q.asIdeal.LiesOver P.asIdeal := ⟨by
    change P.asIdeal = q.asIdeal.comap (algebraMap R2 B)
    rfl⟩
  have hDifferentBase :
      differentIdeal C[X] R2 ≠ ⊥ :=
    finiteExtensionFiniteDifferentIdeal_ne_bot C N
  calc
    multiplicity q.asIdeal
        (Ideal.map (algebraMap R2 B)
          (differentIdeal C[X] R2)) =
        q.asIdeal.ramificationIdx R2 *
          multiplicity P.asIdeal (differentIdeal C[X] R2) :=
      multiplicity_map_eq_ramificationIdx_mul
        (R := R2) (S := B) P q
          (differentIdeal C[X] R2) hDifferentBase
    _ = multiplicity P.asIdeal (differentIdeal C[X] R2) := by
      have hRam : q.asIdeal.ramificationIdx R2 = 1 := by
        exact exactConstantExtensionPresentedFinitePlace_ramificationIdx_eq_one
          C S N hExact q
      rw [hRam]
      simp only [one_mul]


private theorem exactConstantExtension_presented_totalDifferentMultiplicity_eq_infinity
    (hExact : algebraicClosure C N =
      (⊥ : IntermediateField C N))
    (q : ExactConstantExtensionPresentedInfinityPlace C S N) :
    letI : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N
    let E := ExactConstantExtension C N S
    let : Field E := exactConstantExtensionField C N S hExact
    let : Algebra (RatFunc C) E :=
      exactConstantExtensionBaseAlgebra C (RatFunc C) N S
    let : SMul (RatFunc C) E := Algebra.toSMul
    let : Module (RatFunc C) E := Algebra.toModule
    let : FiniteDimensional (RatFunc C) E :=
      finiteDimensional_exactConstantExtension_over_baseRatFunc
        C S N hExact
    let : Algebra.IsSeparable (RatFunc C) E :=
      isSeparable_exactConstantExtension_over_baseRatFunc C S N hExact
    let : Algebra (RatFunc S) E :=
      ratFuncExactConstantExtensionAlgebra C S N hExact
    let : SMul (RatFunc S) E := Algebra.toSMul
    let : Module (RatFunc S) E := Algebra.toModule
    let : Algebra S[X] E :=
      constantExtensionTensorPolynomialAlgebra C S N
    let : SMul S[X] E := Algebra.toSMul
    let : Module S[X] E := Algebra.toModule
    let : IsScalarTower S[X] (RatFunc S) E :=
      IsScalarTower.of_algebraMap_eq' (by
        apply DFunLike.ext _ _
        intro p
        change algebraMap S[X] E p =
          ratFuncToExactConstantExtension C S N hExact
            (algebraMap S[X] (RatFunc S) p)
        exact
          (ratFuncToExactConstantExtension_algebraMap C S N hExact p).symm)
    let : FiniteDimensional (RatFunc S) E :=
      finiteDimensional_over_extendedRatFunc C S N hExact
    let : Algebra.IsSeparable (RatFunc S) E :=
      isSeparable_over_extendedRatFunc C S N hExact
    finiteExtensionTotalDifferentEffectiveDivisor S E
        (exactConstantExtensionPresentedUpstairsPlaceEquiv
          C S N hExact (.inr q)) =
      finiteExtensionTotalDifferentEffectiveDivisor C N
        (exactConstantExtensionPresentedDownstairsPlace
          C S N hExact (.inr q)) := by
  intro E model1 model2 model3 model4 model5 model6 model7 model8 model9
    model10 model11 model12 model13 model14 model15
  let : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N
  rw [exactConstantExtensionPresentedUpstairsPlaceEquiv_apply]
  simp only [exactConstantExtensionPresentedUpstairsPlace,
    exactConstantExtensionPresentedDownstairsPlace,
    finiteExtensionTotalDifferentEffectiveDivisor_inr]
  let A := RatFuncInfinityIntegers C
  let R1 := RatFuncInfinityIntegers S
  let R2 := RatFuncInfinityIntegralClosure C N
  let B := RatFuncInfinityIntegralClosure S E
  let : Algebra N E := exactConstantExtensionAlgebra C N S
  let : SMul N E := Algebra.toSMul
  let : Module N E := Algebra.toModule
  let : IsScalarTower (RatFunc C) N E :=
    exactConstantExtensionBaseTower C (RatFunc C) N S
  let : Algebra A (RatFunc C) := Algebra.ofSubsemiring A
  let : SMul A (RatFunc C) := Algebra.toSMul
  let : Module A (RatFunc C) := Algebra.toModule
  let : IsFractionRing A (RatFunc C) :=
    IsFractionRing.of_algEquiv (ratFuncInfinityFractionRingEquiv C)
  let : Algebra R1 (RatFunc S) := Algebra.ofSubsemiring R1
  let : SMul R1 (RatFunc S) := Algebra.toSMul
  let : Module R1 (RatFunc S) := Algebra.toModule
  let : IsFractionRing R1 (RatFunc S) :=
    IsFractionRing.of_algEquiv (ratFuncInfinityFractionRingEquiv S)
  let : Algebra A N := Algebra.ofSubsemiring A
  let : SMul A N := Algebra.toSMul
  let : Module A N := Algebra.toModule
  let : IsScalarTower A (RatFunc C) N :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra R1 E := Algebra.ofSubsemiring R1
  let : SMul R1 E := Algebra.toSMul
  let : Module R1 E := Algebra.toModule
  let : IsScalarTower R1 (RatFunc S) E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra A R1 :=
    RingHom.toAlgebra (ratFuncInfinityIntegersRingHom C S)
  let : SMul A R1 := Algebra.toSMul
  let : Module A R1 := Algebra.toModule
  let : IsDedekindDomain R2 :=
    integralClosure.isDedekindDomain A (RatFunc C) N
  let : IsDedekindDomain B :=
    integralClosure.isDedekindDomain R1 (RatFunc S) E
  let : Algebra A R2 := inferInstance
  let : SMul A R2 := Algebra.toSMul
  let : Module A R2 := Algebra.toModule
  let : Algebra R2 N := Algebra.ofSubsemiring R2
  let : SMul R2 N := Algebra.toSMul
  let : Module R2 N := Algebra.toModule
  let : IsScalarTower A R2 N :=
    IsScalarTower.of_algebraMap_eq' (by ext z; rfl)
  let : IsIntegralClosure R2 A N :=
    integralClosure.isIntegralClosure A N
  let : Module.Finite A R2 :=
    IsIntegralClosure.finite A (RatFunc C) N R2
  let : Module.IsTorsionFree A R2 :=
    IsIntegralClosure.isTorsionFree A N
  let : Module.IsTorsionFree R1 E := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact (algebraMap (RatFunc S) E).injective.comp
      (IsFractionRing.injective R1 (RatFunc S))
  let : Module.IsTorsionFree R1 B :=
    IsIntegralClosure.isTorsionFree R1 E
  let : Algebra R2 B :=
    exactConstantExtensionInfinityNormalizationAlgebra C S N hExact
  let : SMul R2 B := Algebra.toSMul
  let : Module R2 B := Algebra.toModule
  let : Module.IsTorsionFree R2 B := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact normalization_map_injective Subtype.val Subtype.val
      Subtype.val_injective
      (exactConstantExtensionInfinityNormalizationAlgebra_coe C S N hExact)
  let : IsFractionRing R2 N :=
    IsIntegralClosure.isFractionRing_of_finite_extension
      A (RatFunc C) N R2
  rw [exactConstantExtension_infinityDifferent_eq_map C S N hExact]
  let w := exactConstantExtensionUpstairsInfinityPlace
    C S N hExact q.1 q.2
  let wH := primeOverHeightOne (ratFuncInfinityPlace S) w
  let P := exactConstantExtensionDownstairsInfinityPlace C S N q.1 q.2
  let pH := primeOverHeightOne (ratFuncInfinityPlace C) P
  let : wH.asIdeal.LiesOver pH.asIdeal := ⟨by
    change P.1 = w.1.comap (algebraMap R2 B)
    exact (exactConstantExtensionUpstairsInfinityPlace_under
      C S N hExact q).symm⟩
  have hDifferentBase :
      differentIdeal (RatFuncInfinityIntegers C) R2 ≠ ⊥ :=
    different_ne_bot_of_fraction_fields A R2 (RatFunc C) N
  calc
    multiplicity w.1
        (Ideal.map (algebraMap R2 B)
          (differentIdeal (RatFuncInfinityIntegers C) R2)) =
        w.1.ramificationIdx R2 *
          multiplicity pH.asIdeal
            (differentIdeal (RatFuncInfinityIntegers C) R2) := by
      exact multiplicity_map_eq_ramificationIdx_mul
        (R := R2) (S := B) pH wH
          (differentIdeal (RatFuncInfinityIntegers C) R2) hDifferentBase
    _ = multiplicity P.1
          (differentIdeal (RatFuncInfinityIntegers C) R2) := by
      change w.1.ramificationIdx R2 *
          multiplicity P.1 (differentIdeal A R2) =
        multiplicity P.1 (differentIdeal A R2)
      have hRam : w.1.ramificationIdx R2 = 1 :=
        exactConstantExtensionPresentedInfinityPlace_ramificationIdx_eq_one
          C S N hExact q
      rw [hRam]
      simp only [one_mul]


/-- Exact constant extension preserves the total-different coefficient at
every presented finite or infinity place. -/
theorem exactConstantExtension_presented_totalDifferentMultiplicity_eq
    (hExact : algebraicClosure C N =
      (⊥ : IntermediateField C N))
    (q : ExactConstantExtensionPresentedPlace C S N) :
    letI : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N
    let E := ExactConstantExtension C N S
    let : Field E := exactConstantExtensionField C N S hExact
    let : Algebra (RatFunc C) E :=
      exactConstantExtensionBaseAlgebra C (RatFunc C) N S
    let : SMul (RatFunc C) E := Algebra.toSMul
    let : Module (RatFunc C) E := Algebra.toModule
    let : FiniteDimensional (RatFunc C) E :=
      finiteDimensional_exactConstantExtension_over_baseRatFunc
        C S N hExact
    let : Algebra.IsSeparable (RatFunc C) E :=
      isSeparable_exactConstantExtension_over_baseRatFunc C S N hExact
    let : Algebra (RatFunc S) E :=
      ratFuncExactConstantExtensionAlgebra C S N hExact
    let : SMul (RatFunc S) E := Algebra.toSMul
    let : Module (RatFunc S) E := Algebra.toModule
    let : Algebra S[X] E :=
      constantExtensionTensorPolynomialAlgebra C S N
    let : SMul S[X] E := Algebra.toSMul
    let : Module S[X] E := Algebra.toModule
    let : IsScalarTower S[X] (RatFunc S) E :=
      IsScalarTower.of_algebraMap_eq' (by
        apply DFunLike.ext _ _
        intro p
        change algebraMap S[X] E p =
          ratFuncToExactConstantExtension C S N hExact
            (algebraMap S[X] (RatFunc S) p)
        exact
          (ratFuncToExactConstantExtension_algebraMap C S N hExact p).symm)
    let : FiniteDimensional (RatFunc S) E :=
      finiteDimensional_over_extendedRatFunc C S N hExact
    let : Algebra.IsSeparable (RatFunc S) E :=
      isSeparable_over_extendedRatFunc C S N hExact
    finiteExtensionTotalDifferentEffectiveDivisor S E
        (exactConstantExtensionPresentedUpstairsPlaceEquiv
          C S N hExact q) =
      finiteExtensionTotalDifferentEffectiveDivisor C N
        (exactConstantExtensionPresentedDownstairsPlace
          C S N hExact q) := by
  let : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N
  cases q with
  | inl q =>
    exact exactConstantExtension_presented_totalDifferentMultiplicity_eq_finite
      C S N hExact q
  | inr q =>
    exact exactConstantExtension_presented_totalDifferentMultiplicity_eq_infinity
      C S N hExact q

omit [Fintype C] in
/-- Exact finite extension of the full constant field preserves intrinsic
function-field genus. -/
theorem exactConstantExtension_genus_eq
    [Finite C]
    (hExact : algebraicClosure C N =
      (⊥ : IntermediateField C N)) :
    let E := ExactConstantExtension C N S
    letI : Field E := exactConstantExtensionField C N S hExact
    letI : Algebra (RatFunc S) E :=
      ratFuncExactConstantExtensionAlgebra C S N hExact
    MarkoffRiemannRoch.FunctionField.genus S E = MarkoffRiemannRoch.FunctionField.genus C N := by
  intro E
  let : Fintype C := Fintype.ofFinite C
  let : Field E := exactConstantExtensionField C N S hExact
  let : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N
  let : IsScalarTower C C[X] N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C[X] (RatFunc C) N :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra (RatFunc C) E :=
    exactConstantExtensionBaseAlgebra C (RatFunc C) N S
  let : SMul (RatFunc C) E := Algebra.toSMul
  let : Module (RatFunc C) E := Algebra.toModule
  let : FiniteDimensional (RatFunc C) E :=
    finiteDimensional_exactConstantExtension_over_baseRatFunc
      C S N hExact
  let : Algebra.IsSeparable (RatFunc C) E :=
    isSeparable_exactConstantExtension_over_baseRatFunc C S N hExact
  let : Algebra (RatFunc S) E := ratFuncExactConstantExtensionAlgebra C S N hExact
  let : SMul (RatFunc S) E := Algebra.toSMul
  let : Module (RatFunc S) E := Algebra.toModule
  let : FiniteDimensional (RatFunc S) E :=
    finiteDimensional_over_extendedRatFunc C S N hExact
  let : Algebra.IsSeparable (RatFunc S) E :=
    isSeparable_over_extendedRatFunc C S N hExact
  let extendedConstantAlgebra : Algebra S E :=
    RingHom.toAlgebra ((algebraMap (RatFunc S) E).comp
      (algebraMap S (RatFunc S)))
  let tensorConstantAlgebra : Algebra S E :=
    Algebra.TensorProduct.leftAlgebra
  have hconstantMap (s : S) :
      (@algebraMap S E _ _ extendedConstantAlgebra) s =
        (@algebraMap S E _ _ tensorConstantAlgebra) s := by
    exact (ratFuncToExactConstantExtension C S N hExact).commutes s
  have hConstantAlgebra :
      tensorConstantAlgebra = extendedConstantAlgebra := by
    apply Algebra.algebra_ext
    intro s
    exact (hconstantMap s).symm
  have hIntrinsicGenus :
      @MarkoffRiemannRoch.FunctionField.genus S E _ _ tensorConstantAlgebra =
        @MarkoffRiemannRoch.FunctionField.genus S E _ _ extendedConstantAlgebra := by
    rw [hConstantAlgebra]
  have htensorPolynomialMap (s : S) :
      (@algebraMap S E _ _ tensorConstantAlgebra) s =
        (@algebraMap S[X] E _ _
          (constantExtensionTensorPolynomialAlgebra C S N))
            (algebraMap S S[X] s) := by
    change (s ⊗ₜ[C] (1 : N)) =
      Polynomial.aeval
        (polynomialTensorCancelEvaluationPoint C S N)
        (Polynomial.C s)
    simp
  let : Algebra S E := extendedConstantAlgebra
  let : SMul S E := Algebra.toSMul
  let : Algebra S[X] E :=
    constantExtensionTensorPolynomialAlgebra C S N
  let : SMul S[X] E := Algebra.toSMul
  let : IsScalarTower S[X] (RatFunc S) E :=
    IsScalarTower.of_algebraMap_eq fun p =>
      (ratFuncToExactConstantExtension_algebraMap C S N hExact p).symm
  let : IsScalarTower S S[X] E :=
    IsScalarTower.of_algebraMap_eq' (by
      apply DFunLike.ext _ _
      intro s
      exact (hconstantMap s).trans (htensorPolynomialMap s))
  let : MarkoffRiemannRoch.FunctionField.IsFullConstantField C N :=
    (MarkoffRiemannRoch.FunctionField.isFullConstantField_iff_algebraicClosure_eq_bot C N).2
      hExact
  let : MarkoffRiemannRoch.FunctionField.IsFullConstantField S E :=
    (MarkoffRiemannRoch.FunctionField.isFullConstantField_iff_algebraicClosure_eq_bot S E).2
      (by
        simpa only [E] using
          (exactConstantExtension_extended_algebraicClosure_eq_bot
            C S N hExact))
  calc
    @MarkoffRiemannRoch.FunctionField.genus S E _ _ tensorConstantAlgebra =
        @MarkoffRiemannRoch.FunctionField.genus S E _ _ extendedConstantAlgebra :=
      hIntrinsicGenus
    _ = MarkoffRiemannRoch.FunctionField.Chart.genus S E :=
      MarkoffRiemannRoch.FunctionField.genus_eq_genusChart S E
    _ = MarkoffRiemannRoch.FunctionField.Chart.genus C N :=
      exactConstantExtension_chart_genus_eq_of_presentedMultiplicity
        C S N hExact
          (exactConstantExtension_presented_totalDifferentMultiplicity_eq
            C S N hExact)
    _ = MarkoffRiemannRoch.FunctionField.genus C N :=
      (MarkoffRiemannRoch.FunctionField.genus_eq_genusChart C N).symm

end

end BGS.HasseWeil
