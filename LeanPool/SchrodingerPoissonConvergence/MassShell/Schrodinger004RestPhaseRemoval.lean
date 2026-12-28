/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerDerivation at
27c3d0b032cb0b7c6a372ef8279217545df042cf. -/
module

public import LeanPool.SchrodingerPoissonConvergence.MassShell.Schrodinger003PositiveEnergy

/-! SCHRODINGER-004: remove the positive rest energy from the carrier. -/

@[expose] public section

namespace SchrodingerFormal

noncomputable section


theorem rest_phase_removal_adds_back (mass momentum : ℝ) :
    restPhaseRemovedEnergy mass momentum + mass =
      relativisticEnergy mass momentum := by
  unfold restPhaseRemovedEnergy
  ring

theorem rest_phase_removed_energy_nonnegative
    (mass momentum : ℝ) (hMass : 0 ≤ mass) :
    0 ≤ restPhaseRemovedEnergy mass momentum := by
  unfold restPhaseRemovedEnergy
  have hGe := relativistic_energy_ge_mass mass momentum hMass
  linarith

theorem schrodinger_stage04 : SchrodingerStage04 := by
  intro mass momentum
  exact rest_phase_removal_adds_back mass momentum

end
end SchrodingerFormal
