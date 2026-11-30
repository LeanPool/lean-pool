/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.CrystallineFrobenius.CrystallineReductionTwist

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Compatibility of the crystalline test point maps with reduction. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry TensorProduct Ideal WittVector Fact CharP Comparison
  Algebra.TensorProduct ConcreteCategory PadicTest ModuleCat.Algebra MulSemiringAction Function
  ULift Set

/-- The comparison point maps commute with a crystalline test reduction twist. -/
lemma crystalline_test_reduction_square {p : ℕ} [ThePrime p] [CrysPeriodAlgebra (p := p)]
    {R : CommRingCat} [Algebra R OC] {k : Type} [CommRing k] [Algebra (WittVector p k) Amax]
    (reduction : R →+* WittVector p k ⧸ pdIdeal (WittVector p k))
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
      (reduced.app c).hom r = (testToThickening c r) ^ p ^ a.toAdd) :
    (sourceTwist ≫ Functor.whiskerLeft (PadicTest.twist γ) initial) ≫
      Functor.whiskerRight (crystallineTestReductionTwist a γ hA fixed)
        (pdReduction reduction) = reduced := by
  let τ := crystallineTestRingTwist a γ hA
  let twist := PadicTest.twist γ
  apply NatTrans.ext
  funext c
  apply ext_apply
  intro r
  change pdQuotientMap (τ c).hom
    ((initial.app (twist.obj c)).hom ((sourceTwist.app c).hom r)) = (reduced.app c).hom r
  erw [sourceEval c r, initialEval (twist.obj c) r, reductionEval c r]
  exact crystallineTestRingTwist_pdQuotient a γ hA c r

end GRH
