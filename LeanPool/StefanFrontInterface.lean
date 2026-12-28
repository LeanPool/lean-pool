/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.StefanFrontInterface.Attainment
public import LeanPool.StefanFrontInterface.Basic
public import LeanPool.StefanFrontInterface.Evolution
public import LeanPool.StefanFrontInterface.Falsification
public import LeanPool.StefanFrontInterface.Interval
public import LeanPool.StefanFrontInterface.Regimes

/-!
# Stefan front interface: prescribed heat, first passage, and joint observations

Source: url:https://github.com/malahydeal/lean-pool/tree/ee592190a9ad71b2b6b1e36677ed3ebb6873de52/LeanPool/StefanFrontInterface
Authors: Joseph Bolle
Status: verified
Main declarations: `LeanPool.StefanFrontInterface.front_profile_exact`,
  `LeanPool.StefanFrontInterface.derived_front_law`,
  `LeanPool.StefanFrontInterface.threshold_regime_exact`,
  `LeanPool.StefanFrontInterface.width_flips_meltthrough`,
  `LeanPool.StefanFrontInterface.cross_readout_consistency`,
  `LeanPool.StefanFrontInterface.width_identification`,
  `LeanPool.StefanFrontInterface.interval_readout_bounds`,
  `LeanPool.StefanFrontInterface.interval_width_bounds`,
  `LeanPool.StefanFrontInterface.interval_common_width`,
  `LeanPool.StefanFrontInterface.front_evolution`,
  `LeanPool.StefanFrontInterface.direction_evolution`,
  `LeanPool.StefanFrontInterface.accumulation_exact`,
  `LeanPool.StefanFrontInterface.tolerance_attainment`,
  `LeanPool.StefanFrontInterface.finite_arrival_obstruction`,
  `LeanPool.StefanFrontInterface.driven_attainment`,
  `LeanPool.StefanFrontInterface.admissible_regimes`,
  `LeanPool.StefanFrontInterface.scaling_regimes`,
  `LeanPool.StefanFrontInterface.degeneracy_obstruction`,
  `LeanPool.StefanFrontInterface.falsification_kill_criteria`,
  `LeanPool.StefanFrontInterface.capstone_stefan_front`,
  `LeanPool.StefanFrontInterface.scheduled_first_passage`,
  `LeanPool.StefanFrontInterface.joint_width_observations`,
  `LeanPool.StefanFrontInterface.latentHeat_separated_observations`,
  `LeanPool.StefanFrontInterface.positive_advance_feasible`
Tags: mathematical-physics, interface, falsification
MSC: 80A22, 35R35
-/

/-!
# Prescribed-heat Stefan front

The Stefan energy balance relates the heat-flux jump across the interface
to the latent heat consumed by moving it. See [Continuum Methods for
Industry, §1.2, equation (1.5)](https://people.maths.ox.ac.uk/howell/Infomm/notes1.pdf#page=2).
This reduced discrete model prescribes the delivered heat and the
latent coefficient per unit width. Each advance solves `L * advance = q`.

For a varying nonnegative heat schedule, first passage is equivalent to
crossing the cumulative critical heat threshold at the same step.
With known positive latent heat, the two width bands and pulse bounds
give a first-heat interval that is nonempty exactly when the observations
are feasible under the stated band and pulse hypotheses. When the bands
are separated and the first admits a width at or above the initial width,
two explicit bounds characterize the feasible positive coefficients.
Their denominators are the extreme width advances after clipping the
first band at the initial width.

With constant positive heat and each advance smaller than ε, a front
starting at or below the target has a sample where the front minus the
target is in [0, ε) and no earlier sample is above the target. Exact arrival
uses equality of cumulative and
critical heat. With positive delivered heat, a positive latent coefficient
can realize precisely the positive advance targets.

Joseph Bolle directed the work, and Kai wrote most of the original Lean
proofs. Greg D. Partin is credited for the C19 background.
-/
