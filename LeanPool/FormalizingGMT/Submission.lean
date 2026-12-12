/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FormalizingGMT.MarstrandTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_mattila_14_10 :
    ∀ {n : ℕ} {s : ℝ},
      0 < s →
        ∀ (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))),
          μ.Regular →
            0 <
                (μ : Set (EuclideanSpace ℝ (Fin n)) → ENNReal)
                  (positiveFiniteDensityExistsSet s μ) →
              ∃ (k : ℕ), s = (↑k : ℝ) :=
  _root_.mattila_14_10

public theorem problem_mattila_14_11 :
    ∀ {n : ℕ} (ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))),
      IsSUniform (↑n : ℝ) ν →
        ∃ (K : ENNReal),
          0 < K ∧
            K ≠ ⊤ ∧
              ν =
                HSMul.hSMul (β := MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) K
                  MeasureTheory.MeasureSpace.volume :=
  _root_.mattila_14_11
