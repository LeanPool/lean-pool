/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Malliavin.ClarkOconeSolution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open MeasureTheory ProbabilityTheory PalomarClarkOcone
open scoped ENNReal NNReal Real Topology InnerProductSpace

public theorem problem_generated_clark_ocone.{u} :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
      [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
      [SecondCountableTopology W]
      {P : Measure W} [IsGaussian (E := W) P] {B : ℝ≥0 → W → ℝ}
      (_hB : IsPreBrownianReal B P)
      (coordinate : ℝ≥0 → StrongDual ℝ W)
      (_coordinate_apply : ∀ t w, B t w = coordinate t w)
      (_generated : IsWienerGenerated B)
      (hsm : ∀ t, StronglyMeasurable (B t))
      {filtration : Filtration ℝ≥0 ‹MeasurableSpace W›}
      (_hnat : filtration = Filtration.natural B hsm),
      ∃ (timeDerivative : Lp (CameronMartin.Space P) 2 P →ₗᵢ[ℝ] TimeProcessL2 P)
          (itoIntegral : PredictableProcessL2 filtration P →L[ℝ] RandomL2 P),
        (∀ h : CameronMartin.Space P,
          (∀ t, ⟪h, CameronMartin.ofDual P (coordinate t)⟫_ℝ = 0) → h = 0) ∧
        (∀ t (G : RandomL2 P),
          (timeDerivative (smulLp (CameronMartin.ofDual P (coordinate t)) G) :
              ℝ≥0 × W → ℝ) =ᵐ[nonnegativeLebesgueMeasure.prod P]
            fun p ↦ (Set.Ioc 0 t).indicator (1 : ℝ≥0 → ℝ) p.1 * G p.2) ∧
        (∀ U, ‖itoIntegral U‖ = ‖U‖) ∧
        (∀ U, ∫ w, itoIntegral U w ∂P = 0) ∧
        (∀ {a b : ℝ≥0} (_hab : a ≤ b)
            (Z : lpMeas ℝ ℝ (filtration a) 2 P),
          ∃ U : PredictableProcessL2 filtration P,
            (U : ℝ≥0 × W → ℝ) =ᵐ[nonnegativeLebesgueMeasure.prod P]
              (fun p ↦ (Set.Ioc a b).indicator (1 : ℝ≥0 → ℝ) p.1 *
                (Z : W → ℝ) p.2) ∧
            (itoIntegral U : W → ℝ) =ᵐ[P]
              fun w ↦ (Z : W → ℝ) w * (B b w - B a w)) ∧
        (∀ G : RandomL2 P, ∃ U : PredictableProcessL2 filtration P,
          G = expectationL2 G + itoIntegral U) ∧
        ∀ {F : RandomL2 P} {η : Lp (CameronMartin.Space P) 2 P},
          InGraphClosure P F η →
            ∃ G : ℝ≥0 × W → ℝ,
              StronglyMeasurable[filtration.predictable] G ∧
              (predictableProjection (P := P) filtration (timeDerivative η) :
                  ℝ≥0 × W → ℝ) =ᵐ[nonnegativeLebesgueMeasure.prod P] G ∧
              (∀ᵐ t ∂nonnegativeLebesgueMeasure, 0 < t →
                (fun w ↦ G (t, w)) =ᵐ[P]
                  P[(fun w ↦ (timeDerivative η : ℝ≥0 × W → ℝ) (t, w)) |
                    filtration t]) ∧
              F = expectationL2 F +
                itoIntegral (predictableProjection (P := P) filtration (timeDerivative η)) :=
  _root_.PalomarClarkOcone.generated_clark_ocone
