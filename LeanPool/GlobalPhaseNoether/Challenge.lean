/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanPool.GlobalPhaseNoether.Imports
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_phase_potential_contraction
    : ∀ {Site Edge : Type} [Fintype Site] [Fintype Edge]
        (chi0Value : ℝ) (s : LeanDirac.State Site)
        (bond : Edge → LeanDirac.Bond Site),
        LeanNoether.substratePotentialFirstVariation chi0Value s
          (LeanNoether.commonPhaseTangent s) bond = 0 := by
  sorry

public theorem problem_phase_lagrangian_derivative
    : ∀ {Site Edge : Type} [Fintype Site] [Fintype Edge]
        (chi0Value B : ℝ) (s : LeanDirac.State Site)
        (v : LeanDirac.Velocity Site)
        (bond : Edge → LeanDirac.Bond Site),
        HasDerivAt
          (fun eps : ℝ =>
            LeanDirac.substrateLagrangian chi0Value B
              (LeanDirac.stateLine s (LeanNoether.commonPhaseTangent s) eps)
              (LeanNoether.velocityLineV40_5 v
                (LeanNoether.commonPhaseVelocityTangent v) eps)
              bond)
          0 0 := by
  sorry
