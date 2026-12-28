/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PulseEvolution.Attainment
public import LeanPool.PulseEvolution.Basic
public import LeanPool.PulseEvolution.Energy
public import LeanPool.PulseEvolution.Evolution
public import LeanPool.PulseEvolution.Falsification

/-!
# Pulse evolution on a discrete harmonic chain: kick-drift iteration, recoil attainment, finite propagation, and modified-energy invariance

Source: url:https://github.com/malahydeal/lean-pool/tree/95d173159c503720ff16eb9af0131a8153ac23d4/LeanPool/PulseEvolution
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.PulseEvolution.momentum_evolve_preserved`,
  `LeanPool.PulseEvolution.rigid_exact_evolution`,
  `LeanPool.PulseEvolution.finite_propagation_impulse`, `LeanPool.PulseEvolution.step_invertible`,
  `LeanPool.PulseEvolution.affine_prestress_end_forces`,
  `LeanPool.PulseEvolution.impulse_recoil_attainment`,
  `LeanPool.PulseEvolution.attainment_nonunique`, `LeanPool.PulseEvolution.recoil_attainment_iff`,
  `LeanPool.PulseEvolution.driven_recoil_attainment`,
  `LeanPool.PulseEvolution.impulse_energy_excess`, `LeanPool.PulseEvolution.energy_change_exact`,
  `LeanPool.PulseEvolution.modified_energy_evolve_invariant`,
  `LeanPool.PulseEvolution.energy_floor_iff_rigid`, `LeanPool.PulseEvolution.recoil_threshold_iff`,
  `LeanPool.PulseEvolution.capstone_pulse_evolution`
Tags: mathematical-physics, discrete-dynamics, kick-drift, attainment
MSC: 70F99, 65P10
-/

/-!
## Overview

The finite rational chain has uniform site mass, nearest-neighbour springs, and free ends.
The unforced and driven systems share a kick followed by a drift with the post-kick velocities.
Momentum and modified energy are conserved in the unforced evolution, with nonzero site mass
needed for the modified-energy identity. The impulse and driven attainment results specify
the initial state or forcing and the relevant nondegenerate mass and time-step hypotheses.

The recoil threshold concerns a prescribed impulse at a valid site on a chain with positive
total mass. The energy-floor characterization assumes positive site mass and stiffness on
a nonempty chain. The project-level metadata records the pinned Lean source and background.
-/
