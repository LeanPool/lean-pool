/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PLAcceleratedNesterovLean.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_nesterov_pl_accelerated_rate.{u_1} :
    ∀ {d : ℕ} (L μ : NNReal),
      ∃ (ρ : ℝ),
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) (M : Type u_1)
          [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
          [IsManifold (E := EuclideanSpace ℝ (Fin k))
              (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin k))) 2 M]
          [Nonempty M] (ι : M → EuclideanSpace ℝ (Fin d)),
          Manifold.IsSmoothEmbedding (E₁ := EuclideanSpace ℝ (Fin k)) (E₃ :=
              EuclideanSpace ℝ (Fin d)) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin k)))
              (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) 2 ι →
            Set.range ι = PLAcceleratedNesterovLean.argminSet f →
              ∀ (U : Set (EuclideanSpace ℝ (Fin d))),
                IsOpen U →
                  Set.range ι ⊆ U →
                    ContDiffOn ℝ 2 f U →
                      (0 < (↑μ : ℝ) ∧
                          DifferentiableOn ℝ f U ∧
                            ∀ x ∈ U,
                              ‖gradient f x‖ ^ 2 ≥
                                2 * (↑μ : ℝ) * (f x - PLAcceleratedNesterovLean.fStar f)) →
                        LipschitzOnWith L (gradient f) U →
                          ∃ (Ū : Set (EuclideanSpace ℝ (Fin d))),
                            IsOpen Ū ∧
                              Set.range ι ⊆ Ū ∧
                                Ū ⊆ U ∧
                                  ∀ x₀ ∈ Ū,
                                    ∀ (t : ℕ),
                                      (PLAcceleratedNesterovLean.nesterovSeqGen f
                                              (1 / (↑L : ℝ)) ρ
                                              { x := x₀, v := 0 :
                                                PLAcceleratedNesterovLean.NesterovState d }
                                              t).x ∈
                                          U ∧
                                        (PLAcceleratedNesterovLean.nesterovSeqGen f
                                                  (1 / (↑L : ℝ)) ρ
                                                  { x := x₀, v := 0 :
                                                    PLAcceleratedNesterovLean.NesterovState
                                                      d }
                                                  t).lookahead
                                              (1 / (↑L : ℝ)) ∈
                                            U ∧
                                          f
                                                (PLAcceleratedNesterovLean.nesterovSeqGen f
                                                    (1 / (↑L : ℝ)) ρ
                                                    { x := x₀, v := 0 :
                                                      PLAcceleratedNesterovLean.NesterovState
                                                        d }
                                                    t).x -
                                              PLAcceleratedNesterovLean.fStar f ≤
                                            2 *
                                                Real.exp
                                                  (-((↑t : ℝ) / √((↑L : ℝ) / (↑μ : ℝ)))) *
                                              (f x₀ - PLAcceleratedNesterovLean.fStar f) :=
  _root_.PLAcceleratedNesterovLean.nesterov_pl_accelerated_rate
