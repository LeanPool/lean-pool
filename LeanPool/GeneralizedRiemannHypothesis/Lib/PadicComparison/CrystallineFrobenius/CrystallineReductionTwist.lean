/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.CrystallineFrobenius.CrystallinePeriodTwist

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Compatibility of crystalline test ring and period coefficient twists. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry TensorProduct Ideal WittVector Fact CharP Comparison
  Algebra.TensorProduct ConcreteCategory PadicTest ModuleCat.Algebra MulSemiringAction Function
  ULift Set

/-- A Frobenius–Galois twist that fixes the base Witt vectors acts on crystalline tests. -/
noncomputable def crystallineTestReductionTwist {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] {k : Type} [CommRing k] [Algebra (WittVector p k) Amax]
    (a : Multiplicative ℕ) (γ : Gp p)
    (hA : ∀ (m : FrobGal (p := p)) (v : Ainf (p := p)),
      m • algebraMap Ainf Amax v = algebraMap Ainf Amax (m • v))
    (fixed : ∀ w : WittVector p k, toRingHom FrobGal Amax (a, γ)
      (algebraMap (WittVector p k) Amax w) = algebraMap (WittVector p k) Amax w) :
    PadicTest.twist γ ⋙ (crystallineComparison (p := p) (WittVector p k)).φ ⟶
      (crystallineComparison (p := p) (WittVector p k)).φ :=
  let τ := crystallineTestRingTwist a γ hA
  let hτ := @crystallineTestRingTwist_tmul p _ _ a γ hA
  ⟨fun c ↦ ⟨ofHom { toRingHom := (τ c).hom, commutes' := fun _ ↦ hτ (fixed _) (map_one _) }⟩,
    by intros; ext; apply τ.naturality_apply⟩

/-- Crystalline period comparison commutes with a twist fixing the base Witt vectors. -/
lemma crystalline_coefficients_commute {p : ℕ} [ThePrime p]
    [CrysPeriodAlgebra (p := p)] {k : Type} [CommRing k] [Algebra (WittVector p k) Amax]
    (a : Multiplicative ℕ) (γ : Gp p)
    (hA : ∀ (m : FrobGal (p := p)) (v : Ainf (p := p)),
      m • algebraMap Ainf Amax v = algebraMap Ainf Amax (m • v))
    (fixed : ∀ w : WittVector p k, toRingHom FrobGal Amax (a, γ)
      (algebraMap (WittVector p k) Amax w) = algebraMap (WittVector p k) Amax w) :
    let crystal := crystallineComparison (p := p) (WittVector p k)
    (crystal.trans (crystallinePeriodTwist a γ hA)).coeffHom =
      Functor.whiskerRight (crystallineTestReductionTwist a γ hA fixed) _ ≫ crystal.coeffHom := by
  ext c x
  dsimp only [Comparison.trans, crystallinePeriodTwist, crystallineTestReductionTwist,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.comp_app]
  exact congr(⟨$(by simp) ⊗ₜ _⟩)

end GRH
