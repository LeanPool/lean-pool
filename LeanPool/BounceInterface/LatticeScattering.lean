/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
C19 sector inputs credited to Greg D. Partin; see project card sources.
-/

module

public import LeanPool.BounceInterface.Lattice
public import LeanPool.BounceInterface.CoherentStack

/-!
# Discrete lattice step scattering

Declared one-bond lattice step: amplitudes satisfying the two
matching equations are uniquely the reflect/transmit coefficients,
with exact flux conservation. This restores the coherent/lattice
headline removed by the measured-extension upload. It does not
derive amplitudes from full C19 dynamics; Greg D. Partin's C19
inputs are credited in the card, not claimed here.
-/

namespace LeanPool.BounceInterface

public section

/-- Lattice step scattering is unique and flux conserving. -/
theorem lattice_step_scattering (z1 z2 r t : Rat)
    (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0)
    (hm : Matching z1 z2 r t) :
    r = reflect z1 z2 ∧ t = transmit z1 z2
    ∧ reflectedEnergy z1 z2 + transmittedEnergy z1 z2 = 1 := by
  obtain ⟨hr, ht⟩ := matching_unique z1 z2 h1 h2 hsum r t hm
  exact ⟨hr, ht, energy_conservation z1 z2 h2 hsum⟩

/-- No lattice step with positive impedances totally reflects. -/
theorem lattice_step_no_total_reflection (z1 z2 : Rat)
    (h1 : 0 < z1) (h2 : 0 < z2) :
    reflectedEnergy z1 z2 < 1 ∧ 0 < transmittedEnergy z1 z2 :=
  ⟨reflectedEnergy_lt_one z1 z2 h1 h2,
   transmittedEnergy_pos z1 z2 h1 h2⟩

end

end LeanPool.BounceInterface
