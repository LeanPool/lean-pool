/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.CrystallineFrobenius.CrystallineTestReductionSquare

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Compatibility of crystalline period pullback with reduction. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry TensorProduct Ideal WittVector Fact CharP Comparison
  Algebra.TensorProduct ConcreteCategory PadicTest ModuleCat.Algebra MulSemiringAction Function
  ULift Set

/-- Crystalline period pullback agrees with the twisted reduction on test points. -/
lemma crystalline_comparison_square {p : ℕ} [ThePrime p] [CrysPeriodAlgebra (p := p)]
    {R : CommRingCat} [Algebra R OC] {k : Type} [CommRing k] [Algebra (WittVector p k) Amax]
    (reduction : R →+* WittVector p k ⧸ pdIdeal (WittVector p k))
    {X : CommAlg R ⥤ Type 1} (V : Subfunctor X) (n : ℕ)
    (a : Multiplicative ℕ) (γ : Gp p)
    (hA : ∀ (m : FrobGal (p := p)) (v : Ainf (p := p)),
      m • algebraMap Ainf Amax v = algebraMap Ainf Amax (m • v))
    (fixed : ∀ w : WittVector p k, toRingHom FrobGal Amax (a, γ)
      (algebraMap (WittVector p k) Amax w) = algebraMap (WittVector p k) Amax w)
    (sourceTwist : algFunctor ⋙ restrictAlg R OC ⟶
      PadicTest.twist γ ⋙ algFunctor ⋙ restrictAlg R OC)
    (sourceEval : ∀ c (r : c.ProdRing), (sourceTwist.app c).hom r = r)
    (initial reduced : algFunctor ⋙ restrictAlg R OC ⟶
      (crystallineComparison (p := p) (WittVector p k)).φ ⋙ pdReduction reduction)
    (initialEval : ∀ c (r : c.ProdRing),
      (initial.app c).hom r = testToThickening c r)
    (reductionEval : ∀ c (r : c.ProdRing),
      (reduced.app c).hom r = (testToThickening c r) ^ p ^ a.toAdd)
    (z : H (pdReduction reduction ⋙ freeAb V.toFunctor)
      (crystallineTestCoeff (p := p) (WittVector p k)) n) :
    let crystal := crystallineComparison (p := p) (WittVector p k)
    let F := freeAb V.toFunctor
    (crystallinePeriodTwist a γ hA).pull (Functor.whiskerRight sourceTwist F) n
        (crystal.pull (Functor.whiskerRight initial F) n z) =
      crystal.pull (Functor.whiskerRight reduced F) n z := by
  exact pull_trans_whiskerRight_of_reduction (crystallineComparison (p := p) (WittVector p k))
    (crystallinePeriodTwist a γ hA) initial sourceTwist
    (crystallineTestReductionTwist a γ hA fixed) reduced
    (crystalline_coefficients_commute a γ hA fixed)
    (crystalline_test_reduction_square reduction a γ hA fixed sourceTwist sourceEval
      initial reduced initialEval reductionEval)
    (freeAb V.toFunctor) z

end GRH
