/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LeanModularForms.GeneralizedResidueTheory.GeneralizedResidueTheorem
public import LeanPool.LeanModularForms.ValenceFormula.TextbookForm
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_generalizedResidueTheorem :
    ∀ (U : Set ℂ),
      IsOpen U →
        ∀ (S : Set ℂ),
          (∀ s ∈ S, s ∈ U) →
            (∀ s ∈ S, ∃ ε > 0, ∀ s' ∈ S, s' ≠ s → ε ≤ ‖s' - s‖) →
              IsClosed S →
                ∀ (S0 : Finset ℂ),
                  (∀ s ∈ S0, s ∈ S) →
                    ∀ (f : ℂ → ℂ),
                      DifferentiableOn ℂ f (U \ (↑S0 : Set ℂ)) →
                        ∀ (γ : PiecewiseC1Immersion),
                          IsNullHomologous γ U →
                            (∀ t ∈ Set.Icc γ.a γ.b, γ.toFun t ∈ S → γ.toFun t ∈ S0) →
                              (∀ s ∈ S0, MeromorphicAt f s) →
                                (SatisfiesConditionA' γ S0 fun (s : ℂ) ↦ poleOrderAt f s) →
                                  SatisfiesConditionB γ f S0 →
                                    Measurable γ.toFun →
                                      (∀ s ∈ S0, γ.toFun γ.a ≠ s ∧ γ.toFun γ.b ≠ s) →
                                        (∀ s ∈ S0,
                                            ∀ t₁ ∈ Set.Icc γ.a γ.b,
                                              ∀ t₂ ∈ Set.Icc γ.a γ.b,
                                                γ.toFun t₁ = s → γ.toFun t₂ = s → t₁ = t₂) →
                                          Filter.Tendsto
                                            (fun (ε : ℝ) ↦
                                              ∫ (t : ℝ) in γ.a..γ.b,
                                                cauchyPrincipalValueIntegrandOn S0 f γ.toFun
                                                  ε t)
                                            (nhdsWithin 0 (Set.Ioi 0))
                                            (nhds
                                              (2 * (↑Real.pi : ℂ) * Complex.I *
                                                ∑ s ∈ S0,
                                                  generalizedWindingNumber' γ.toFun γ.a γ.b
                                                      s *
                                                    residueAt f s)) :=
  _root_.generalizedResidueTheorem

public theorem problem_valence_formula_textbook_orbit_finsum :
    ∀ {k : ℤ}
      (f :
        ModularForm
          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma 1))
          k),
      f ≠ 0 →
        (↑(orderAtCusp' f) : ℂ) +
                1 / 2 *
                  (↑(orderOfVanishingAt' (⇑f : UpperHalfPlane → ℂ) ellipticPointI') : ℂ) +
              1 / 3 *
                (↑(orderOfVanishingAt' (⇑f : UpperHalfPlane → ℂ) ellipticPointRho') : ℂ) +
            ∑ᶠ (q : NonEllOrbit), ordOrbitQ f q =
          (↑k : ℂ) / 12 :=
  _root_.valence_formula_textbook_orbit_finsum
