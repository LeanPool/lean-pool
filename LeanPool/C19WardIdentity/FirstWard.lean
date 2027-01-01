/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.Handoff
public import LeanPool.GlobalPhaseNoether.PhaseContraction
public import LeanPool.LatticeDiracDerivation.Gauge.MatterPhase

/-! C19 Ward identity: FirstWard results. -/

@[expose] public section

namespace C19Ward

open LeanDirac

noncomputable section

variable {Site Edge : Type} [Fintype Site] [Fintype Edge]

/-- A constant matter-phase test has no bond-angle difference, so its exact
native potential first variation vanishes on every state. -/
theorem matter_phase_first_ward (s : State Site) (bond : Edge → Bond Site) :
    LeanGauge.Matter.variation s bond
      (LeanGauge.Matter.rotation s (fun _ => 1)) = 0 := by
  rw [LeanGauge.Matter.phase_variation]
  simp

/-- The simultaneous phase tangent has zero first variation of the complete
native potential, including the area and direct chi spring. -/
theorem common_phase_first_ward (s : State Site) (bond : Edge → Bond Site) :
    substratePotentialFirstVariation 19 s
      (LeanNoether.commonPhaseTangent s) bond = 0 :=
  LeanNoether.substrate_potential_phase_contraction_zero 19 s bond

/-- The full native action has zero directional derivative along its common
global phase, without assuming any equilibrium or replacing its two fields. -/
theorem full_action_first_ward (s : State Site) (v : Velocity Site)
    (bond : Edge → Bond Site) :
    HasDerivAt
      (fun eps : ℝ =>
        substrateLagrangian 19 1
          (stateLine s (LeanNoether.commonPhaseTangent s) eps)
          (LeanNoether.velocityLineCanonical v
            (LeanNoether.commonPhaseVelocityTangent v) eps)
          bond)
      0 0 :=
  LeanNoether.substrate_lagrangian_phase_directional_derivative_zero
    19 1 s v bond

end
end C19Ward
