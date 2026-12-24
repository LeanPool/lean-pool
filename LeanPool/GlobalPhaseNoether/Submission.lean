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
    : ∀ {Site : Type} {Edge : Type*} [Fintype Site] [Fintype Edge]
        (chi0Value : ℝ) (s : LeanDirac.State Site)
        (bond : Edge → LeanDirac.Bond Site),
        LeanDirac.substratePotentialFirstVariation chi0Value s
          (LeanNoether.commonPhaseTangent s) bond = 0 :=
  LeanNoether.substrate_potential_phase_contraction_zero

public theorem problem_phase_lagrangian_derivative
    : ∀ {Site : Type} {Edge : Type*} [Fintype Site] [Fintype Edge]
        (chi0Value B : ℝ) (s : LeanDirac.State Site)
        (v : LeanDirac.Velocity Site)
        (bond : Edge → LeanDirac.Bond Site),
        HasDerivAt
          (fun eps : ℝ =>
            LeanDirac.substrateLagrangian chi0Value B
              (LeanDirac.stateLine s (LeanNoether.commonPhaseTangent s) eps)
              (LeanNoether.velocityLineCanonical v
                (LeanNoether.commonPhaseVelocityTangent v) eps)
              bond)
          0 0 :=
  LeanNoether.substrate_lagrangian_phase_directional_derivative_zero

public theorem problem_canonical_momentum_derivative
    : ∀ {Site : Type} [Fintype Site]
        (B : ℝ) (v direction : LeanDirac.Velocity Site),
        HasDerivAt
          (fun eps : ℝ => LeanDirac.kinetic B
            (LeanNoether.velocityLineCanonical v direction eps))
          (LeanNoether.canonicalKineticMomentum B v direction) 0 :=
  LeanNoether.canonical_momentum_is_kinetic_directional_derivative
