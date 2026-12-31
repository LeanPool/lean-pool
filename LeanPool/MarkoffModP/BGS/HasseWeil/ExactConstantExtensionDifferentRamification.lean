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

/- Modified for Lean Pool to compile ramification transport independently. -/

/-!
# Ramification in presented normalizations after exact constant extension

Transport finite and infinity places to the canonical normalization used by
the exact constant-extension tower, where their ramification is already
known to be trivial.
-/

@[expose] public section

open scoped Polynomial TensorProduct

namespace BGS.HasseWeil

/-- The normalization map is injective when its composite in the target field is injective. -/
theorem normalizationAlgebraMap_injective_of_commutes
    {R B N E : Type*} [CommRing R] [CommRing B] [Field N] [Field E]
    [Algebra R B] [Algebra N E]
    (i : R → N) (j : B → E) (hi : Function.Injective i)
    (hcompat : ∀ x, j (algebraMap R B x) = algebraMap N E (i x)) :
    Function.Injective (algebraMap R B) := by
  intro x y hxy
  apply hi
  apply (algebraMap N E).injective
  exact (hcompat x).symm.trans ((congrArg j hxy).trans (hcompat y))

/-- Transport lying over through a commutative square of ring homomorphisms. -/
theorem liesOver_comap_of_commuting_ringHoms
    {A R B C : Type*} [CommRing A] [CommRing R] [CommRing B] [CommRing C]
    [Algebra A C] [Algebra R B]
    (e : C →+* B) (f : A →+* R)
    (hcomp : e.comp (algebraMap A C) = (algebraMap R B).comp f)
    (p : Ideal A) (r : Ideal R) (q : Ideal B) [q.LiesOver r]
    (hbase : r.comap f = p) : (q.comap e).LiesOver p := by
  constructor
  change p = Ideal.comap (algebraMap A C) (q.comap e)
  rw [Ideal.comap_comap, hcomp, ← Ideal.comap_comap]
  change p = Ideal.comap f (q.under R)
  rw [← (inferInstance : q.LiesOver r).over, hbase]

noncomputable section

open BGS.CorvajaZannier IsDedekindDomain


variable (C S N : Type*) [Field C] [Field S] [Field N]
  [Fintype C] [Finite S]
  [Algebra (RatFunc C) N] [FiniteDimensional (RatFunc C) N]
  [Algebra.IsSeparable (RatFunc C) N]
  [Algebra C S] [FiniteDimensional C S] [IsGalois C S]

/-- Classical equality on the enlarged constant field for the different-coefficient
    calculation. -/
local instance (priority := 10000)
    exactConstantDifferentCoefficientConstantsDecidableEq
    (K : Type*) : DecidableEq K :=
  infinityBridgeDecidableEqConstants K

/-- Classical equality on rational functions over the enlarged constants for the different
    coefficient. -/
local instance (priority := 10001)
    exactConstantDifferentCoefficientRatFuncDecidableEq
    (K : Type*) [Field K] : DecidableEq (RatFunc K) :=
  infinityBridgeDecidableEqRatFuncConstants K

/-- The algebra structure from `C` to `N` used in the exact constant extension different
    coefficient construction. -/
local instance exactConstantDifferentCoefficientBaseConstantAlgebra :
    Algebra C N :=
  bridgeBaseConstantAlgebra C N

local instance exactConstantDifferentCoefficientBaseConstantTower :
    IsScalarTower C (RatFunc C) N :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The equivalence between compatible integral closures preserves the underlying field element. -/
theorem integralClosureAlgEquivRatFuncFiniteOfEq_apply_coe
    {k T : Type*} [Field k] [Field T] [Algebra (RatFunc k) T]
    (a : Algebra k[X] T)
    (h : ratFuncInducedPolynomialAlgebra k T = a)
    (x : letI := a; integralClosure k[X] T) :
    letI := a
    (((integralClosureAlgEquivRatFuncFiniteOfEq k T a h) x :
        RatFuncFiniteIntegralClosure k T) : T) = x := by
  subst a
  rfl

/-- Transport ramification indices along an algebra equivalence of the upper Dedekind domains. -/
theorem ramificationIdx_eq_of_heightOneSpectrum_algEquiv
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
  let q' := heightOneSpectrumEquivOfAlgEquiv e q
  have hIdeal : q'.asIdeal = Ideal.map e.toRingHom q.asIdeal := by
    dsimp only [q']
    rw [heightOneSpectrumEquivOfAlgEquiv_asIdeal]
    exact (Ideal.map_comap_of_equiv e.toRingEquiv).symm
  have hBase : p.asIdeal.map (algebraMap R B) =
      (p.asIdeal.map (algebraMap R A)).map e.toRingHom := by
    rw [Ideal.map_map]
    congr 1
    ext r
    exact (e.commutes r).symm
  have hMap (I J : Ideal A) : I.map e.toRingHom ≤ J.map e.toRingHom ↔ I ≤ J :=
    e.toRingEquiv.idealComapOrderIso.symm.le_iff_le
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p.asIdeal q'.asIdeal
      (Ideal.map_ne_bot_of_ne_bot p.ne_bot),
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p.asIdeal q.asIdeal
      (Ideal.map_ne_bot_of_ne_bot p.ne_bot)]
  apply multiplicity_eq_of_emultiplicity_eq
  rw [emultiplicity_eq_emultiplicity_iff]
  intro n
  rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, hIdeal, hBase, ← Ideal.map_pow]
  exact hMap _ _

/-- A prime in the explicit `S[X]`-normalization is unramified over its
contracted prime in the original `C[X]`-normalization.  The proof transports
the prime to the canonical `C[X]`-normalization used by the place tower and
then invokes unramifiedness of exact constant extensions. -/
theorem exactConstantExtensionPresentedFinitePlace_ramificationIdx_eq_one
    (hExact : algebraicClosure C N =
      (⊥ : IntermediateField C N))
    (q : letI : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N;
      letI : Algebra S[X] (ExactConstantExtension C N S) :=
        bridgeTargetPolynomialAlgebra C S N;
      HeightOneSpectrum
        (integralClosure S[X] (ExactConstantExtension C N S))) :
    letI : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N
    let E := ExactConstantExtension C N S
    letI : Field E := exactConstantExtensionField C N S hExact
    letI : Algebra (RatFunc C) E :=
      exactConstantExtensionBaseAlgebra C (RatFunc C) N S
    letI : Algebra (RatFunc S) E :=
      ratFuncExactConstantExtensionAlgebra C S N hExact
    letI : Algebra S[X] E :=
      constantExtensionTensorPolynomialAlgebra C S N
    let R2 := RatFuncFiniteIntegralClosure C N
    let B := integralClosure S[X] E
    letI : Algebra R2 B :=
      exactConstantExtensionFiniteNormalizationAlgebra C S N
    q.asIdeal.ramificationIdx R2 = 1 := by
  intro E R2 B
  let : Algebra C[X] N := ratFuncInducedPolynomialAlgebra C N
  let : IsScalarTower C C[X] N := IsScalarTower.of_algebraMap_eq' rfl
  let : Field E := exactConstantExtensionField C N S hExact
  let : Algebra (RatFunc C) E := exactConstantExtensionBaseAlgebra C (RatFunc C) N S
  let : SMul (RatFunc C) E := Algebra.toSMul
  let : Module (RatFunc C) E := Algebra.toModule
  let : FiniteDimensional (RatFunc C) E :=
    finiteDimensional_exactConstantExtension_over_baseRatFunc C S N hExact
  let : Algebra.IsSeparable (RatFunc C) E :=
    isSeparable_exactConstantExtension_over_baseRatFunc C S N hExact
  let : Algebra (RatFunc S) E := ratFuncExactConstantExtensionAlgebra C S N hExact
  let : SMul (RatFunc S) E := Algebra.toSMul
  let : Module (RatFunc S) E := Algebra.toModule
  let : Algebra S[X] E := constantExtensionTensorPolynomialAlgebra C S N
  let : SMul S[X] E := Algebra.toSMul
  let : Module S[X] E := Algebra.toModule
  let : Algebra S[X] (RatFunc S) := inferInstance
  let : IsFractionRing S[X] (RatFunc S) := inferInstance
  let : IsScalarTower S[X] (RatFunc S) E :=
    IsScalarTower.of_algebraMap_eq fun p =>
      (ratFuncToExactConstantExtension_algebraMap C S N hExact p).symm
  let : FiniteDimensional (RatFunc S) E := finiteDimensional_over_extendedRatFunc C S N hExact
  let : Algebra.IsSeparable (RatFunc S) E := isSeparable_over_extendedRatFunc C S N hExact
  let CC := RatFuncFiniteIntegralClosure C E
  let CS := RatFuncFiniteIntegralClosure S E
  let : Algebra C[X] (RatFunc C) := inferInstance
  let : IsFractionRing C[X] (RatFunc C) := inferInstance
  let : IsScalarTower C[X] (RatFunc C) N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C C[X] N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsDedekindDomain R2 := IsIntegralClosure.isDedekindDomain C[X] (RatFunc C) N R2
  let : Module.IsTorsionFree C[X] N := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    change Function.Injective
      ((algebraMap (RatFunc C) N).comp (algebraMap C[X] (RatFunc C)))
    exact (algebraMap (RatFunc C) N).injective.comp
      (RatFunc.algebraMap_injective C)
  let : Module.IsTorsionFree C[X] R2 := IsIntegralClosure.isTorsionFree C[X] N
  let : Algebra C R2 :=
    RingHom.toAlgebra
      ((algebraMap C[X] R2).comp (algebraMap C C[X]))
  let : SMul C R2 := Algebra.toSMul
  let : Module C R2 := Algebra.toModule
  let : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain S[X] (RatFunc S) E B
  let : Algebra R2 B := exactConstantExtensionFiniteNormalizationAlgebra C S N
  let : SMul R2 B := Algebra.toSMul
  let : Module R2 B := Algebra.toModule
  let : Algebra N E := exactConstantExtensionAlgebra C N S
  let : SMul N E := Algebra.toSMul
  let : Module N E := Algebra.toModule
  let : IsScalarTower (RatFunc C) N E := exactConstantExtensionBaseTower C (RatFunc C) N S
  let : Algebra C[X] E :=
    RingHom.toAlgebra
      ((algebraMap (RatFunc C) E).comp (algebraMap C[X] (RatFunc C)))
  let : SMul C[X] E := Algebra.toSMul
  let : Module C[X] E := Algebra.toModule
  let : IsScalarTower C[X] (RatFunc C) E := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra C[X] S[X] := Polynomial.algebra C S
  let : IsScalarTower C[X] S[X] E :=
    IsScalarTower.of_algebraMap_eq' (by
      apply DFunLike.ext _ _
      intro p
      change algebraMap (RatFunc C) E
          (algebraMap C[X] (RatFunc C) p) =
        algebraMap S[X] E (algebraMap C[X] S[X] p)
      rw [IsScalarTower.algebraMap_apply S[X] (RatFunc S) E]
      rw [rationalBase_algebraMap_eq C S N hExact]
      apply congrArg (algebraMap (RatFunc S) E)
      exact ratFuncCoefficientAlgHom_algebraMap C S p)
  let : Algebra R2 CC := (finiteIntegralClosureMap C N E).toAlgebra
  let : SMul R2 CC := Algebra.toSMul
  let : Module R2 CC := Algebra.toModule
  let : IsDedekindDomain CC := IsIntegralClosure.isDedekindDomain C[X] (RatFunc C) E CC
  let : Algebra S CC := exactConstantExtensionFiniteIntegralClosureConstantAlgebra C N S hExact
  let : Algebra S CS :=
    RingHom.toAlgebra
      ((algebraMap S[X] CS).comp (algebraMap S S[X]))
  let eS := integralClosureAlgEquivRatFuncFiniteOfAlgebraMap
    S E (constantExtensionTensorPolynomialAlgebra C S N)
      (ratFuncToExactConstantExtension_algebraMap C S N hExact)
  let eBase := exactConstantExtensionFiniteClosureBaseChangeAlgEquiv C S N hExact
  let eRing : B ≃+* CC := eS.toRingEquiv.trans eBase.toRingEquiv.symm
  let e : B ≃ₐ[R2] CC :=
    AlgEquiv.ofCommutes eRing fun x => by
        apply Subtype.ext
        have heBaseCoe (y : CC) :
            ((eBase y : CS) : E) = y := by
          exact integralClosureRingEquivOfIntegralTower_coe C[X] S[X] E y
        have heBaseSymmCoe (z : CS) :
            ((eBase.symm z : CC) : E) = z := by
          calc
            ((eBase.symm z : CC) : E) =
                ((eBase (eBase.symm z) : CS) : E) :=
              (heBaseCoe (eBase.symm z)).symm
            _ = (z : E) := congrArg Subtype.val (eBase.apply_symm_apply z)
        calc
          ((eRing ((algebraMap R2 B) x) : CC) : E) =
              ((eS ((algebraMap R2 B) x) : CS) : E) :=
            heBaseSymmCoe (eS ((algebraMap R2 B) x))
          _ = (((algebraMap R2 B) x : B) : E) :=
            integralClosureAlgEquivRatFuncFiniteOfEq_apply_coe
              (constantExtensionTensorPolynomialAlgebra C S N)
              (ratFuncInducedPolynomialAlgebra_eq S E
                (constantExtensionTensorPolynomialAlgebra C S N)
                (ratFuncToExactConstantExtension_algebraMap C S N hExact))
              ((algebraMap R2 B) x)
          _ = (((algebraMap R2 CC) x : CC) : E) := by
            change
              (((finiteFieldConstantExtensionIntegralClosureRingEquiv C S N)
                (1 ⊗ₜ[C] x) : B) : E) =
                algebraMap N E (x : N)
            exact finiteFieldConstantExtensionIntegralClosureRingEquiv_tmul
              C S N 1 x
  have hTargetInjective : Function.Injective (algebraMap R2 CC) := by
    intro x y hxy
    apply Subtype.ext
    apply (algebraMap N E).injective
    exact congrArg Subtype.val hxy
  let : Module.IsTorsionFree R2 CC :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hTargetInjective
  let : Module.IsTorsionFree R2 B :=
    Function.Injective.moduleIsTorsionFree e e.injective
      (fun r x => e.toLinearMap.map_smul' r x)
  let P := exactConstantExtensionDownstairsFinitePlace C S N hExact q
  let Q := exactConstantExtensionCompatibleBaseFinitePlace C S N hExact q
  have hQ : heightOneSpectrumEquivOfAlgEquiv e q = Q := by
    apply (HeightOneSpectrum.equivOfRingEquiv eBase.toRingEquiv).injective
    calc
      HeightOneSpectrum.equivOfRingEquiv eBase.toRingEquiv
          (heightOneSpectrumEquivOfAlgEquiv e q) =
          heightOneSpectrumEquivOfAlgEquiv eS q := by
            rfl
      _ = exactConstantExtensionUpstairsFinitePlace C S N hExact q := by
        exact
          (exactConstantExtensionUpstairsFinitePlace_eq_compatibleNormalizationTransport
            C S N hExact q).symm
      _ = HeightOneSpectrum.equivOfRingEquiv eBase.toRingEquiv Q := by
        exact
          (exactConstantExtensionCompatibleBaseFinitePlace_baseChange
            C S N hExact q).symm
  let q' := heightOneSpectrumEquivOfAlgEquiv e q
  let : q.asIdeal.LiesOver P.asIdeal := ⟨by
    change P.asIdeal = q.asIdeal.comap (algebraMap R2 B)
    rfl⟩
  let : q'.asIdeal.LiesOver P.asIdeal := ⟨by
    change P.asIdeal = q'.asIdeal.comap (algebraMap R2 CC)
    rw [show q' = Q by exact hQ]
    exact congrArg HeightOneSpectrum.asIdeal
      (exactConstantExtensionCompatibleBaseFinitePlace_under_original
        C S N hExact q).symm⟩
  calc
    q.asIdeal.ramificationIdx R2 =
        (heightOneSpectrumEquivOfAlgEquiv e q).asIdeal.ramificationIdx R2 :=
      (ramificationIdx_eq_of_heightOneSpectrum_algEquiv e P q).symm
    _ = Q.asIdeal.ramificationIdx R2 := by rw [hQ]
    _ = 1 := by
      exact exactConstantExtensionFinitePlace_ramificationIdx_eq_one
        C S N hExact Q

/-- Every prime in the explicit extended infinity normalization is unramified
over the original infinity normalization. -/
theorem exactConstantExtensionPresentedInfinityPlace_ramificationIdx_eq_one
    (hExact : algebraicClosure C N =
      (⊥ : IntermediateField C N))
    (q : ExactConstantExtensionPresentedInfinityPlace C S N) :
    let E := ExactConstantExtension C N S
    letI : Field E := exactConstantExtensionField C N S hExact
    letI : Algebra (RatFunc C) E :=
      exactConstantExtensionBaseAlgebra C (RatFunc C) N S
    letI : Algebra (RatFunc S) E :=
      ratFuncExactConstantExtensionAlgebra C S N hExact
    let R2 := RatFuncInfinityIntegralClosure C N
    let B := RatFuncInfinityIntegralClosure S E
    letI : Algebra R2 B :=
      exactConstantExtensionInfinityNormalizationAlgebra C S N hExact
    (exactConstantExtensionUpstairsInfinityPlace
      C S N hExact q.val q.property).val.ramificationIdx R2 = 1 := by
  intro E R2 B
  let A := RatFuncInfinityIntegers C
  let R1 := RatFuncInfinityIntegers S
  let : Field E := exactConstantExtensionField C N S hExact
  let : Algebra (RatFunc C) E := exactConstantExtensionBaseAlgebra C (RatFunc C) N S
  let : SMul (RatFunc C) E := Algebra.toSMul
  let : Module (RatFunc C) E := Algebra.toModule
  let : FiniteDimensional (RatFunc C) E :=
    finiteDimensional_exactConstantExtension_over_baseRatFunc C S N hExact
  let : Algebra.IsSeparable (RatFunc C) E :=
    isSeparable_exactConstantExtension_over_baseRatFunc C S N hExact
  let : Algebra N E := exactConstantExtensionAlgebra C N S
  let : SMul N E := Algebra.toSMul
  let : Module N E := Algebra.toModule
  let : IsScalarTower (RatFunc C) N E :=
    exactConstantExtensionBaseTower C (RatFunc C) N S
  let : Algebra (RatFunc S) E := ratFuncExactConstantExtensionAlgebra C S N hExact
  let : SMul (RatFunc S) E := Algebra.toSMul
  let : Module (RatFunc S) E := Algebra.toModule
  let : DistribMulAction (RatFunc S) E := Module.toDistribMulAction
  let : MulAction (RatFunc S) E := DistribMulAction.toMulAction
  let : FiniteDimensional (RatFunc S) E :=
    finiteDimensional_over_extendedRatFunc C S N hExact
  let : Algebra.IsSeparable (RatFunc S) E :=
    isSeparable_over_extendedRatFunc C S N hExact
  let CC := RatFuncInfinityIntegralClosure C E
  let : Algebra A (RatFunc C) := Algebra.ofSubsemiring A
  let : SMul A (RatFunc C) := Algebra.toSMul
  let : Module A (RatFunc C) := Algebra.toModule
  let : Algebra R1 (RatFunc S) := Algebra.ofSubsemiring R1
  let : SMul R1 (RatFunc S) := Algebra.toSMul
  let : Module R1 (RatFunc S) := Algebra.toModule
  let : IsFractionRing A (RatFunc C) :=
    IsFractionRing.of_algEquiv (ratFuncInfinityFractionRingEquiv C)
  let : IsFractionRing R1 (RatFunc S) :=
    IsFractionRing.of_algEquiv (ratFuncInfinityFractionRingEquiv S)
  let : Algebra A N := Algebra.ofSubsemiring A
  let : SMul A N := Algebra.toSMul
  let : Module A N := Algebra.toModule
  let : IsScalarTower A (RatFunc C) N :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra A E := Algebra.ofSubsemiring A
  let : SMul A E := Algebra.toSMul
  let : Module A E := Algebra.toModule
  let : Module.IsTorsionFree A E := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact (algebraMap (RatFunc C) E).injective.comp
      (IsFractionRing.injective A (RatFunc C))
  let : IsScalarTower A (RatFunc C) E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra R1 E := Algebra.ofSubsemiring R1
  let : SMul R1 E := Algebra.toSMul
  let : Module R1 E := Algebra.toModule
  let : Algebra A R1 :=
    RingHom.toAlgebra (ratFuncInfinityIntegersRingHom C S)
  let : SMul A R1 := Algebra.toSMul
  let : Module A R1 := Algebra.toModule
  let : Module.Finite A R1 :=
    ratFuncInfinityIntegers_coefficient_moduleFinite C S
  let : Algebra.IsIntegral A R1 := by infer_instance
  let : IsScalarTower A R1 E :=
    IsScalarTower.of_algebraMap_eq' (by
      ext z
      change algebraMap (RatFunc C) E z.val =
        algebraMap (RatFunc S) E (ratFuncCoefficientAlgHom C S z.val)
      exact DFunLike.congr_fun
        (rationalBase_algebraMap_eq C S N hExact) z.val)
  let : IsDedekindDomain R2 :=
    integralClosure.isDedekindDomain A (RatFunc C) N
  let : IsDedekindDomain B :=
    integralClosure.isDedekindDomain R1 (RatFunc S) E
  let : IsDedekindDomain CC :=
    integralClosure.isDedekindDomain A (RatFunc C) E
  let : Algebra A R2 := inferInstance
  let : SMul A R2 := Algebra.toSMul
  let : Module A R2 := Algebra.toModule
  let : Module.IsTorsionFree A R2 :=
    IsIntegralClosure.isTorsionFree A N
  let : Algebra A CC := inferInstance
  let : SMul A CC := Algebra.toSMul
  let : Module A CC := Algebra.toModule
  let : Module.IsTorsionFree A CC :=
    IsIntegralClosure.isTorsionFree A E
  let : Module.IsTorsionFree R1 E := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact (algebraMap (RatFunc S) E).injective.comp
      (IsFractionRing.injective R1 (RatFunc S))
  let : Module.IsTorsionFree R1 B :=
    IsIntegralClosure.isTorsionFree R1 E
  let : Algebra R2 B := exactConstantExtensionInfinityNormalizationAlgebra C S N hExact
  let : SMul R2 B := Algebra.toSMul
  let : Module R2 B := Algebra.toModule
  let : Algebra R2 CC := (infinityIntegralClosureMap C N E).toAlgebra
  let : SMul R2 CC := Algebra.toSMul
  let : Module R2 CC := Algebra.toModule
  let : IsScalarTower A R2 CC :=
    IsScalarTower.of_algebraMap_eq' (by
      ext z
      rfl)
  let eRing : CC ≃+* B :=
    integralClosureRingEquivOfIntegralTower A R1 E
  let e : CC ≃ₐ[R2] B :=
    AlgEquiv.ofCommutes eRing fun x => by
        apply Subtype.ext
        calc
          ((eRing ((algebraMap R2 CC) x) : B) : E) =
              ((algebraMap R2 CC) x : CC) :=
            integralClosureRingEquivOfIntegralTower_coe A R1 E _
          _ = algebraMap N E (x : N) := rfl
          _ = ((algebraMap R2 B) x : B) :=
            (exactConstantExtensionInfinityNormalizationAlgebra_coe
              C S N hExact x).symm
  have hTargetInjective : Function.Injective (algebraMap R2 CC) :=
    normalizationAlgebraMap_injective_of_commutes Subtype.val Subtype.val
      Subtype.val_injective (fun _ => rfl)
  let : Module.IsTorsionFree R2 CC :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 hTargetInjective
  let : Module.IsTorsionFree R2 B :=
    Function.Injective.moduleIsTorsionFree e.symm e.symm.injective
      (fun r x => e.symm.toLinearMap.map_smul' r x)
  let w := exactConstantExtensionUpstairsInfinityPlace C S N hExact q.val q.property
  let QI : Ideal CC := Ideal.comap eRing.toRingHom w.val
  have hQIPrime : QI.IsPrime := Ideal.comap_isPrime (f := eRing.toRingHom) (K := w.val)
  have heMap : eRing.toRingHom.comp (algebraMap A CC) =
      (algebraMap R1 B).comp (ratFuncInfinityIntegersRingHom C S) := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    calc
      ((eRing (algebraMap A CC x) : B) : E) =
          ((algebraMap A CC x : CC) : E) :=
        integralClosureRingEquivOfIntegralTower_coe A R1 E _
      _ = algebraMap (RatFunc C) E x.val := rfl
      _ = algebraMap (RatFunc S) E
            (ratFuncCoefficientAlgHom C S x.val) :=
        DFunLike.congr_fun
          (rationalBase_algebraMap_eq C S N hExact) x.val
      _ = ((algebraMap R1 B
            (ratFuncInfinityIntegersRingHom C S x) : B) : E) := rfl
  have hQIOver : QI.LiesOver (ratFuncInfinityPlace C).asIdeal :=
    liesOver_comap_of_commuting_ringHoms eRing.toRingHom
      (ratFuncInfinityIntegersRingHom C S) heMap
      (ratFuncInfinityPlace C).asIdeal (ratFuncInfinityPlace S).asIdeal w.val
      (ratFuncInfinityIntegersRingHom_comap_infinityPlace C S)
  let Q : FiniteExtensionInfinityPlace C E :=
    ⟨QI, hQIPrime, hQIOver⟩
  let qH := primeOverHeightOne (ratFuncInfinityPlace C) Q
  let wH := primeOverHeightOne (ratFuncInfinityPlace S) w
  have hCompat : heightOneSpectrumEquivOfAlgEquiv e qH = wH := by
    apply HeightOneSpectrum.ext
    rw [heightOneSpectrumEquivOfAlgEquiv_asIdeal]
    dsimp only [qH, wH, primeOverHeightOne, Q, QI]
    exact Ideal.comap_of_equiv eRing.symm
  let P := infinityPlaceUnder C N E Q
  let pH := primeOverHeightOne (ratFuncInfinityPlace C) P
  let : qH.asIdeal.LiesOver pH.asIdeal := ⟨by
    dsimp only [qH, pH, primeOverHeightOne]
    change P.val = Q.val.comap (algebraMap R2 CC)
    exact infinityPlaceUnder_asIdeal C N E Q⟩
  let : (heightOneSpectrumEquivOfAlgEquiv e qH).asIdeal.LiesOver
      pH.asIdeal := ⟨by
    rw [hCompat]
    dsimp only [wH, pH, primeOverHeightOne]
    change P.val = w.val.comap (algebraMap R2 B)
    rw [show P.val = Q.val.comap (algebraMap R2 CC) by
      exact infinityPlaceUnder_asIdeal C N E Q]
    ext x
    change eRing (algebraMap R2 CC x) ∈ w.val ↔
      algebraMap R2 B x ∈ w.val
    have he := e.commutes x
    change eRing (algebraMap R2 CC x) = algebraMap R2 B x at he
    rw [he]⟩
  change w.val.ramificationIdx R2 = 1
  calc
    w.val.ramificationIdx R2 =
        (heightOneSpectrumEquivOfAlgEquiv e qH).asIdeal.ramificationIdx R2 := by
      rw [hCompat]
      rfl
    _ = qH.asIdeal.ramificationIdx R2 :=
      ramificationIdx_eq_of_heightOneSpectrum_algEquiv e pH qH
    _ = 1 := by
      exact exactConstantExtensionInfinityPlace_ramificationIdx_eq_one
        C S N hExact Q

end

end BGS.HasseWeil
