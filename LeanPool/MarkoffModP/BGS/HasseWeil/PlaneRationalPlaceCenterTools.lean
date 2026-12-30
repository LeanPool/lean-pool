/-
Copyright (c) 2026 Yuma Mizuno. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuma Mizuno
-/
module


public import LeanPool.MarkoffModP.BGS.HasseWeil.PlaneAffineRationalPlaceComparison
public import LeanPool.MarkoffModP.BGS.HasseWeil.OnePointLeadingCoefficient
public import LeanPool.MarkoffModP.BGS.HasseWeil.RatFuncParameterPole
public import LeanPool.MarkoffModP.BGS.HasseWeil.GeneralSquareFieldStepanovCount
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.RamificationInertia.Basic

/- Modified for Lean Pool to compile the local center arguments separately. -/

/-!
# Polynomial relations and centers of valuation subrings

Lift roots with unit leading coefficient into a valuation subring, descend
their polynomial relations to the residue field, and characterize the
valuation subring centered at a discrete valuation ring.
-/

@[expose] public section

open scoped Polynomial BigOperators

namespace BGS.HasseWeil

noncomputable section

open BGS.CorvajaZannier IsDedekindDomain Polynomial

/-- A root lies in a valuation subring when the polynomial has unit leading coefficient. -/
theorem mem_valuationSubring_of_aeval_eq_zero_of_leadingCoeff_isUnit
    {A E : Type*} [CommRing A] [Field E] (V : ValuationSubring E)
    [Algebra A V] [Algebra A E] [IsScalarTower A V E]
    (F : A[X]) (x : E)
    (hinjective : Function.Injective (algebraMap A E))
    (hlcUnit : IsUnit (algebraMap A V F.leadingCoeff))
    (hroot : Polynomial.aeval x F = 0) : x ∈ V := by
  let G : V[X] := F.map (algebraMap A V)
  have hmap : Function.Injective (algebraMap A V) := by
    intro p q hpq
    apply hinjective
    have h := congrArg (algebraMap V E) hpq
    simpa only [IsScalarTower.algebraMap_apply A V E] using h
  have hGUnit : IsUnit G.leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective hmap F]
    exact hlcUnit
  have hGRoot : Polynomial.aeval x G = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq A V E]
    exact hroot
  let H : V[X] := hGUnit.unit⁻¹ • G
  have hHMonic : H.Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hGUnit
  have hHRoot : Polynomial.aeval x H = 0 := by
    change Polynomial.aeval x (hGUnit.unit⁻¹ • G) = 0
    rw [Units.smul_def, map_smul, hGRoot, smul_zero]
  have hintegral : IsIntegral V x := ⟨H, hHMonic, hHRoot⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintegral
  exact hy ▸ y.property

/-- A polynomial relation between integral coordinates descends to their residue classes. -/
theorem eval_pair_eq_zero_of_residue_coordinates
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (V : ValuationSubring E) [Algebra K V] [IsScalarTower K V E]
    (m : Ideal V) [m.IsMaximal] (f : MvPolynomial (Fin 2) K)
    (xv yv : V) (a b : K)
    (ha : algebraMap K m.ResidueField a = algebraMap V m.ResidueField xv)
    (hb : algebraMap K m.ResidueField b = algebraMap V m.ResidueField yv)
    (hroot : MvPolynomial.eval₂ (algebraMap K E) ![(xv : E), (yv : E)] f = 0) :
    MvPolynomial.eval ![a, b] f = 0 := by
  let evalV : MvPolynomial (Fin 2) K →+* V :=
    MvPolynomial.eval₂Hom (algebraMap K V) ![xv, yv]
  have hfV : evalV f = 0 := by
    apply Subtype.ext
    change algebraMap V E (MvPolynomial.eval₂ (algebraMap K V) ![xv, yv] f) = 0
    rw [MvPolynomial.eval₂_comp_left, ← IsScalarTower.algebraMap_eq K V E]
    have hcoordinates : (algebraMap V E) ∘ ![xv, yv] = ![(xv : E), (yv : E)] := by
      funext i
      fin_cases i <;> rfl
    rw [hcoordinates]
    exact hroot
  let evalK : MvPolynomial (Fin 2) K →+* K :=
    MvPolynomial.eval₂Hom (RingHom.id K) ![a, b]
  have hcomp : (algebraMap K m.ResidueField).comp evalK =
      (algebraMap V m.ResidueField).comp evalV := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, evalK, evalV,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact (IsScalarTower.algebraMap_apply K V m.ResidueField c).symm
    · intro i
      fin_cases i
      · simpa [evalK, evalV] using ha
      · simpa [evalK, evalV] using hb
  change evalK f = 0
  apply (algebraMap K m.ResidueField).injective
  calc
    algebraMap K m.ResidueField (evalK f) = algebraMap V m.ResidueField (evalV f) :=
      DFunLike.congr_fun hcomp f
    _ = algebraMap K m.ResidueField 0 := by rw [hfV, map_zero, map_zero]

/-- The residue coordinates give the center of the map from the plane coordinate ring. -/
theorem exists_centered_coordinate_hom_of_residue
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (f : MvPolynomial (Fin 2) K) (V : ValuationSubring E)
    [Algebra K V] [IsScalarTower K V E]
    (ι : PlaneCurveCoordinateRing f →ₐ[K] E) (xv yv : V)
    (hι : ∀ j, ι (planeCurveCoordinate f j) = algebraMap V E (![xv, yv] j))
    (hroot : MvPolynomial.eval₂ (algebraMap K E) ![(xv : E), (yv : E)] f = 0)
    (z : AffinePlaneCurvePoint f)
    (hfirst : algebraMap K (IsLocalRing.maximalIdeal V).ResidueField z.val.1 =
      algebraMap V (IsLocalRing.maximalIdeal V).ResidueField xv)
    (hsecond : algebraMap K (IsLocalRing.maximalIdeal V).ResidueField z.val.2 =
      algebraMap V (IsLocalRing.maximalIdeal V).ResidueField yv) :
    ∃ φ : PlaneCurveCoordinateRing f →+* V,
      (∀ r, ((φ r : V) : E) = ι r) ∧
        Ideal.comap φ (IsLocalRing.maximalIdeal V) =
          (affinePlaneCurvePointMaximalIdeal f z).asIdeal := by
  let A := PlaneCurveCoordinateRing f
  let m := IsLocalRing.maximalIdeal V
  let evalV : MvPolynomial (Fin 2) K →+* V :=
    MvPolynomial.eval₂Hom (algebraMap K V) ![xv, yv]
  have hfV : evalV f = 0 := by
    apply Subtype.ext
    simp only [evalV, MvPolynomial.coe_eval₂Hom]
    change algebraMap V E
      (MvPolynomial.eval₂ (algebraMap K V) ![xv, yv] f) = 0
    rw [MvPolynomial.eval₂_comp_left,
      ← IsScalarTower.algebraMap_eq K V E]
    have hcoordinatesE : (algebraMap V E) ∘ ![xv, yv] =
        ![(xv : E), (yv : E)] := by
      funext i
      fin_cases i <;> rfl
    rw [hcoordinatesE]
    exact hroot
  let φ : A →+* V := Ideal.Quotient.lift (Ideal.span {f}) evalV (by
    intro g hg
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hg
    rw [map_mul, hfV, zero_mul])
  have hφE : ∀ r : A, ((φ r : V) : E) = ι r := by
    intro r
    suffices (algebraMap V E).comp φ = ι.toRingHom by
      exact DFunLike.congr_fun this r
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, φ, Ideal.Quotient.lift_mk, evalV,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      change algebraMap V E (algebraMap K V c) = ι (algebraMap K A c)
      rw [ι.commutes, IsScalarTower.algebraMap_apply K V E]
    · intro i
      simp only [RingHom.comp_apply, φ, Ideal.Quotient.lift_mk, evalV,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      change algebraMap V E (![xv, yv] i) = ι (planeCurveCoordinate f i)
      exact (hι i).symm
  have hrescomp : (algebraMap V m.ResidueField).comp φ =
      (algebraMap K m.ResidueField).comp (planeCurvePointEval f z) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, φ, Ideal.Quotient.lift_mk, evalV,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        planeCurvePointEval, Ideal.Quotient.lift_mk]
      exact (IsScalarTower.algebraMap_apply K V m.ResidueField c).symm
    · intro i
      fin_cases i
      · simpa [φ, evalV, planeCurvePointEval] using hfirst.symm
      · simpa [φ, evalV, planeCurvePointEval] using hsecond.symm
  refine ⟨φ, hφE, ?_⟩
  apply Ideal.ext
  intro r
  change φ r ∈ m ↔ planeCurvePointEval f z r = 0
  rw [← Ideal.algebraMap_residueField_eq_zero]
  have hr := DFunLike.congr_fun hrescomp r
  simp only [RingHom.comp_apply] at hr
  rw [hr]
  constructor
  · intro h
    apply (algebraMap K m.ResidueField).injective
    simpa using h
  · intro h
    simp [h]

/-- A nontrivial valuation subring centered at a discrete valuation ring coincides with
the dominating valuation subring. -/
theorem valuationSubring_eq_dominating_of_residue_center
    {A E : Type*} [CommRing A] [IsDomain A] [Field E]
    [Algebra A E] [IsFractionRing A E] (m : MaximalSpectrum A)
    [IsDiscreteValuationRing (Localization.AtPrime m.asIdeal)]
    (V : ValuationSubring E) (φ : A →+* V)
    (hφE : ∀ r, ((φ r : V) : E) = algebraMap A E r)
    (hcenter : Ideal.comap φ (IsLocalRing.maximalIdeal V) = m.asIdeal)
    (hV : V ≠ ⊤) (r0 : A) (hr0mem : r0 ∈ m.asIdeal)
    (hr0map : algebraMap A E r0 ≠ 0) :
    V = dominatingValuationSubring (A := A) (L := E) m := by
  let D := dominatingValuationSubring (A := A) (L := E) m
  let Wsub : Subalgebra A E :=
    Localization.subalgebra.ofField E m.asIdeal.primeCompl
      m.asIdeal.primeCompl_le_nonZeroDivisors
  let : IsDiscreteValuationRing Wsub :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (IsLocalization.algEquiv m.asIdeal.primeCompl
        (Localization.AtPrime m.asIdeal) Wsub).toRingEquiv
  let W : ValuationSubring E :=
    ValuationSubring.ofSubring Wsub.toSubring fun x => by
      simpa [IsLocalization.IsInteger] using
        ValuationRing.isInteger_or_isInteger Wsub x
  let : Algebra A W := Wsub.algebra'
  let : IsLocalization m.asIdeal.primeCompl W :=
    Localization.subalgebra.isLocalization_ofField E
      m.asIdeal.primeCompl m.asIdeal.primeCompl_le_nonZeroDivisors
  let eW : Wsub ≃+* W :=
    { toFun := fun x => ⟨x.val, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let : IsDiscreteValuationRing W :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eW
  have hWV : W ≤ V := by
    intro x hx
    change x ∈ Wsub at hx
    rcases hx with ⟨a, s, hs, rfl⟩
    have haV : algebraMap A E a ∈ V := by
      rw [← hφE a]
      exact (φ a).property
    have hsV : algebraMap A E s ∈ V := by
      rw [← hφE s]
      exact (φ s).property
    let sv : V := φ s
    have hsvNot : sv ∉ IsLocalRing.maximalIdeal V := by
      intro hsv
      apply hs
      rw [← hcenter]
      exact hsv
    have hsvUnit : IsUnit sv := by
      by_contra hunit
      apply hsvNot
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hunit
    have hinvV : (algebraMap A E s)⁻¹ ∈ V := by
      have h := Submonoid.inv_mem_of_isUnit (S := V) hsvUnit
      rwa [hφE s] at h
    exact V.toSubring.mul_mem haV hinvV
  have hWVeq : W = V :=
    ValuationSubring.eq_of_le_of_ne_top W hWV hV
  have hWD : W ≤ D := by
    intro x hx
    change x ∈ Wsub at hx
    rcases hx with ⟨a, s, hs, rfl⟩
    have haD : algebraMap A E a ∈ D :=
      range_le_dominatingValuationSubring m ⟨a, rfl⟩
    have hsD : algebraMap A E s ∈ D :=
      range_le_dominatingValuationSubring m ⟨s, rfl⟩
    let sd : D := ⟨algebraMap A E s, hsD⟩
    have hsdNot : sd ∉ IsLocalRing.maximalIdeal D := by
      intro hsd
      apply hs
      rw [pointIdeal_eq_comap_dominatingValuationSubring_maximalIdeal
        (A := A) (L := E)]
      exact hsd
    have hsdUnit : IsUnit sd := by
      by_contra hunit
      apply hsdNot
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hunit
    have hinvD : (algebraMap A E s)⁻¹ ∈ D :=
      Submonoid.inv_mem_of_isUnit (S := D) hsdUnit
    exact D.toSubring.mul_mem haD hinvD
  have hrNonunits : algebraMap A E r0 ∈ D.nonunits :=
    algebraMap_mem_dominatingValuationSubring_nonunits_of_mem
      (A := A) (L := E) m r0 hr0mem
  have hD : D ≠ ⊤ := by
    intro htop
    have hnontrivial : D.valuation.IsNontrivial :=
      (Valuation.isNontrivial_iff_exists_lt_one D.valuation).2
        ⟨algebraMap A E r0, hr0map, hrNonunits⟩
    exact ((ValuationSubring.eq_top_iff D).mp htop) hnontrivial
  have hWDeq : W = D :=
    ValuationSubring.eq_of_le_of_ne_top W hWD hD
  exact hWVeq.symm.trans hWDeq

/-- The first-coordinate rational-function algebra restricts to the constant-field algebra. -/
theorem planeCurveFirstCoordinate_constantScalarTower
    {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K)
    [IsDomain (PlaneCurveCoordinateRing f)]
    (hx : Transcendental K (planeCurveFunction f 0)) :
    letI := planeCurveFirstCoordinateRatFuncAlgebra f hx
    IsScalarTower K (RatFunc K) (PlaneCurveFunctionField f) := by
  let := planeCurveFirstCoordinateRatFuncAlgebra f hx
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  have h := DFunLike.congr_fun
    (ratFuncSpecialization_comp_polynomial_algebraMap (planeCurveFunction f 0) hx)
    (Polynomial.C c)
  simpa only [RingHom.comp_apply, RatFunc.algebraMap_C, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, RatFunc.algebraMap_eq_C,
    planeCurveFirstCoordinateRatFuncAlgebra_algebraMap_apply] using h.symm

end

end BGS.HasseWeil
