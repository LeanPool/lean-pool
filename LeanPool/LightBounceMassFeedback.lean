/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LightBounceMassFeedback.Attainment
public import LeanPool.LightBounceMassFeedback.Basic
public import LeanPool.LightBounceMassFeedback.Evolution
public import LeanPool.LightBounceMassFeedback.Falsification
public import LeanPool.LightBounceMassFeedback.Regimes

/-!
# Light bounce and mass difference feedback: coupled channels evolve sigma to consensus

Source: url:https://github.com/malahydeal/lean-pool/tree/0546e6ed96666fada1dcd29412b5871f88ffb95d/LeanPool/LightBounceMassFeedback
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.LightBounceMassFeedback.channel_maps_and_inversion`,
  `LeanPool.LightBounceMassFeedback.mass_channel_readout`,
  `LeanPool.LightBounceMassFeedback.light_bounce_channel_readout`,
  `LeanPool.LightBounceMassFeedback.coupled_step_mutual_effect`,
  `LeanPool.LightBounceMassFeedback.invariant_and_difference_evolution`,
  `LeanPool.LightBounceMassFeedback.closed_form_evolution`,
  `LeanPool.LightBounceMassFeedback.variance_dissipation`,
  `LeanPool.LightBounceMassFeedback.consensus_attainment`,
  `LeanPool.LightBounceMassFeedback.driven_attainment`,
  `LeanPool.LightBounceMassFeedback.critical_and_unstable_regimes`,
  `LeanPool.LightBounceMassFeedback.feedback_off_and_one_way`,
  `LeanPool.LightBounceMassFeedback.cross_channel_prediction`,
  `LeanPool.LightBounceMassFeedback.one_channel_obstruction`,
  `LeanPool.LightBounceMassFeedback.mass_record_iff`,
  `LeanPool.LightBounceMassFeedback.falsification_kill_criteria`,
  `LeanPool.LightBounceMassFeedback.capstone_light_bounce_mass_feedback`
Tags: mathematical-physics, interface, feedback, falsification
MSC: 85A05, 35L05
-/

/-! ## Width evolution and observation

The signed feedback law extends PreparedStability's `relaxStep`: equal gains
`a` reproduce that update at parameter `2 * a`. Gains in the unit interval
preserve nonnegative physical widths. With positive outside mass and load,
impedance ratio above one, and distinct nonnegative starts, two consecutive
calibrated mass and reflection readings determine both gains and initial
widths. With nonzero first mass change, three calibrated mass readings
determine the complete mass record through the initial mass estimate, first
increment, and gain sum. The optical readout uses BounceInterface effective
reflection and the ColdFrontMeasured calibrated load inverse.
-/
