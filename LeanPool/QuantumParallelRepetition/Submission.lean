/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.QuantumParallelRepetition.Part12
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_distributionUniformExponential :
    ∃ (c : ℝ),
      0 < c ∧
        ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A]
          [Fintype B] (G : QuantumParallelRepetition.Game X Y A B),
          Nonempty A →
            Nonempty B →
              0 < 1 - QuantumParallelRepetition.entangledValue G →
                ∀ (n : ℕ),
                  0 < n →
                    QuantumParallelRepetition.repeatedEntangledValue G n ≤
                      Real.exp
                        (-(c *
                              ((1 - QuantumParallelRepetition.entangledValue G) ^ 13 /
                                (1 - QuantumParallelRepetition.entangledValue G +
                                  Real.log
                                    (HMul.hMul (α := ℝ) (↑(Fintype.card A) : ℝ)
                                      (↑(Fintype.card B) : ℝ))))) *
                          (↑n : ℝ)) :=
  _root_.QuantumParallelRepetition.distributionUniformExponential
