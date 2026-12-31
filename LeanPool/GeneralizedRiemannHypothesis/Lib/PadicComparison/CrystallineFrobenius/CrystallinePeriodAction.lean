/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.CrystallineFrobenius.CrystallinePeriodSquare

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Frobenius and Galois actions on the crystalline period comparison. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry TensorProduct Ideal WittVector Fact CharP Comparison
  Algebra.TensorProduct ConcreteCategory PadicTest ModuleCat.Algebra MulSemiringAction Function
  ULift Set

/-- A Frobenius–Galois pair acts on a crystalline period by pullback along the twisted reduction. -/
lemma crystalline_period_action {p : ℕ} [ThePrime p] [CrysPeriodAlgebra (p := p)]
    {R : CommRingCat} [Algebra R Ω] [Algebra R OC] {e : Ω →+* PadicAlgCl p}
    (he : ∀ r, e (algebraMap R Ω r) = (algebraMap R OC r).val)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (hj : ∀ (g : Γ) x, toGp g (e x) = e (g • x))
    {k : Type} [CommRing k] [Algebra (WittVector p k) Amax]
    (reduction : R →+* WittVector p k ⧸ pdIdeal (WittVector p k))
    {Y : Over (Spec R)} (V : Subfunctor ((algPoints R R).obj Y)) (n : ℕ)
    (a : Multiplicative ℕ) (γ : Γ)
    (hA : ∀ (m : FrobGal (p := p)) (v : Ainf (p := p)),
      m • algebraMap Ainf Amax v = algebraMap Ainf Amax (m • v))
    (fixed : ∀ w : WittVector p k, toRingHom FrobGal Amax (a, toGp γ)
      (algebraMap (WittVector p k) Amax w) = algebraMap (WittVector p k) Amax w)
    (initial reduced : algFunctor ⋙ restrictAlg R OC ⟶
      (crystallineComparison (p := p) (WittVector p k)).φ ⋙ pdReduction reduction)
    (initialEval : ∀ c (r : c.ProdRing),
      (initial.app c).hom r = testToThickening c r)
    (reductionEval : ∀ c (r : c.ProdRing),
      (reduced.app c).hom r = (testToThickening c r) ^ p ^ a.toAdd)
    (J : Bcris ⊗[ℤ_[p]] ellAdicCohom R Ω n ⟨Y⟩ →ₗ[Bcris]
      H (freeAb (testPoints.obj Y)) crystallineBcrisCoeff n)
    (Js : ∀ (σ : Bcris →ₗ[ℤ_[p]] Bcris)
      (β : PadicTest.twist (toGp γ) ⋙ crystallineBcrisCoeff ⟶ crystallineBcrisCoeff),
      (∀ (c : PadicTest (p := p)) (b : Bcris) (w : WittVector p c.TiltRing),
        (∀ i, w.coeff i ^ p = w.coeff i) →
        β c ⟨b ⊗ₜ .of _ _ (1 ⊗ₜ w)⟩ = ⟨σ b ⊗ₜ .of _ _ (1 ⊗ₜ w)⟩) →
      ∀ x, J (AlgebraTensorModule.map σ
        (.restrictScalars ℤ_[p] ((ellAdicCohom.galoisAction R Ω Γ Y n) γ)) x) =
        (Comparison.of _ β).pull
          (freeAbMap (Functor.whiskerRight (toTwistAlg he hj γ) ((algPoints R R).obj Y)))
          n (J x))
    (value : Bcris ⊗[ℤ_[p]] ellAdicCohom R Ω n ⟨Y⟩)
    {z : H (pdReduction reduction ⋙ freeAb V.toFunctor)
      (crystallineTestCoeff (p := p) (WittVector p k)) n}
    (hC : H.map crystallineBcrisCoeff
      (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι) n (J value) =
      (crystallineComparison (p := p) (WittVector p k)).pull (Functor.whiskerRight initial
        (freeAb V.toFunctor)) n z) :
    H.map crystallineBcrisCoeff (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι)
        n (J (tensorAction _ ((a, toGp γ) : FrobGal)
          (ellAdicCohom.galoisAction R Ω Γ Y n γ) value)) =
      (crystallineComparison (p := p) (WittVector p k)).pull
        (Functor.whiskerRight reduced (freeAb V.toFunctor)) n z := by
  let N := freeAb V.toFunctor
  let comparison := crystallinePeriodTwist a (toGp γ) hA
  let action := DistribSMul.toLinearMap ℤ_[p] Bcris ((a, toGp γ) : FrobGal)
  have comparisonOnTensors (c : PadicTest) (b : Bcris)
      (w : WittVector p c.TiltRing) (h : ∀ i, w.coeff i ^ p = w.coeff i) :
      comparison.coeffHom c ⟨b ⊗ₜ .of _ _ (1 ⊗ₜ w)⟩ =
        ⟨action b ⊗ₜ .of _ _ (1 ⊗ₜ w)⟩ := by
    have fixedWitt : WittVector.map (iterateFrobenius c.TiltRing p a) w = w :=
      ext fun i ↦ congr($(pow_iterate ..) _).symm.trans (iterate_fixed (h i) _)
    erw [crystallinePeriodTwist_value a (toGp γ) hA c b w, fixedWitt]
    rfl
  refine (congrArg (H.map _ _ n) (Js action comparison.coeffHom comparisonOnTensors value)).trans ?_
  let twist := PadicTest.twist (toGp γ)
  let inclusion : freeAb (V.whisker (algFunctor ⋙ restrictAlg R OC)).toFunctor ⟶
      freeAb (testPoints.obj Y) := freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι
  let allPoints : freeAb (testPoints.obj Y) ⟶ twist ⋙ freeAb (testPoints.obj Y) :=
    freeAb.map (Functor.whiskerRight (toTwistAlg he hj γ) ((algPoints R R).obj Y))
  let chartPoints : freeAb (V.whisker (algFunctor ⋙ restrictAlg R OC)).toFunctor ⟶
      twist ⋙ freeAb (V.whisker (algFunctor ⋙ restrictAlg R OC)).toFunctor :=
    Functor.whiskerRight (toTwistAlg he hj γ) N
  have square : inclusion ≫ allPoints = chartPoints ≫ Functor.whiskerLeft twist inclusion := by
    apply freeAb.hom_ext
    intro c x
    rfl
  have comparisonSquare := map_pull_eq_pull_map (c := comparison) square n (J value)
  refine comparisonSquare.trans ?_
  refine (congrArg (comparison.pull chartPoints n) hC).trans ?_
  exact crystalline_comparison_square reduction V n a (toGp γ) hA fixed
    (toTwistAlg he hj γ) (fun _ _ ↦ rfl) initial reduced initialEval reductionEval z

end GRH
