/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LeanQuantumAlg.Algorithms.Grover
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main_success_probability :
    ∀ (M : QuantumAlg.GroverModel) (k : ℕ),
      (((M.diffusion * M.phaseOracle) ^ k).apply
              (QuantumAlg.amplitudeAmplificationState M.θ 0)).probOutcome
          1 =
        Real.sin (QuantumAlg.amplitudeAmplificationAngle M.θ k) ^ 2 :=
  _root_.QuantumAlg.GroverSearch.main_success_probability
