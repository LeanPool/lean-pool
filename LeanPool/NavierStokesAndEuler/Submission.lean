/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NavierStokesAndEuler.Euler.Solution
public import LeanPool.NavierStokesAndEuler.NavierStokes.ComparatorSolution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_navier_stokes_breakdown_R3 :
    ∀ nu > 0,
      ∃ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (f :
        EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
        NavierStokes.Comparator.InitialVelocityConditionDecay u₀ ∧
          NavierStokes.Comparator.ForceConditionDecay f ∧
            ¬∃ (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (p :
                EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
                NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessRn nu u₀ f v p :=
  _root_.NavierStokes.Comparator.navier_stokes_breakdown_R3

public theorem problem_euler_breakdown_R3 :
    ∃ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      Euler.InitialVelocityConditionDecay u₀ ∧
        ¬∃ (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (p :
            EuclideanSpace ℝ (Fin 3) → ℝ → ℝ), Euler.EulerExistenceAndSmoothnessR3 u₀ v p :=
  _root_.Euler.euler_breakdown_R3
