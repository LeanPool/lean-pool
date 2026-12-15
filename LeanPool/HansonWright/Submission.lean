/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HansonWright.Probability.Concentration.HansonWright
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_hanson_wright_inequality_hdp.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
      {X : Fin n → Ω → ℝ} {K : ℝ},
      K = LeanPool.maxSubGaussianPsi2Norm X μ →
        0 < K →
          0 < LeanPool.HansonWright.frobeniusNorm A →
            0 < LeanPool.HansonWright.operatorNorm A →
              ProbabilityTheory.iIndepFun (β := fun (_x : Fin n) ↦ ℝ) X μ →
                (∀ (i : Fin n), LeanPool.HasFiniteSubGaussianPsi2Norm (X i) μ) →
                  ∀ (t : ℝ),
                    0 ≤ t →
                      ENNReal.toReal
                          ((μ : Set Ω → ENNReal)
                            {ω : Ω |
                              t ≤ |LeanPool.HansonWright.centeredQuadraticForm μ A X ω|}) ≤
                        2 *
                          Real.exp
                            (-(1 / (256 * Real.exp 1 ^ 2)) *
                              Min.min
                                (t ^ 2 /
                                  (K ^ 4 * LeanPool.HansonWright.frobeniusNorm A ^ 2))
                                (t / (K ^ 2 * LeanPool.HansonWright.operatorNorm A))) :=
  _root_.LeanPool.HansonWright.hanson_wright_inequality_hdp
