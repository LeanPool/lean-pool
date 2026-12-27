/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaBeat.Attainment
public import LeanPool.DensitySigmaBeat.Basic
public import LeanPool.DensitySigmaBeat.BeatTiming
public import LeanPool.DensitySigmaBeat.Evolution
public import LeanPool.DensitySigmaBeat.Falsification
public import LeanPool.DensitySigmaBeat.Midpoint
public import LeanPool.DensitySigmaBeat.Orbit

/-!
# Implicit midpoint dynamics and exact width laws for a two-sector beat

Source: url:https://github.com/malahydeal/lean-pool/tree/a44ac0b9d4e4ffffe81237258d4b53d3c9e02707/LeanPool/DensitySigmaBeat
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.DensitySigmaBeat.midpoint_step_iff`,
  `LeanPool.DensitySigmaBeat.relative_evolve_rotation`,
  `LeanPool.DensitySigmaBeat.relative_orbit_return_iff`,
  `LeanPool.DensitySigmaBeat.relative_orbit_injective`,
  `LeanPool.DensitySigmaBeat.sector_power_evolve_preserved`,
  `LeanPool.DensitySigmaBeat.step_invertible`, `LeanPool.DensitySigmaBeat.equal_width_no_beat`,
  `LeanPool.DensitySigmaBeat.beatTurn_closed_form_sign`,
  `LeanPool.DensitySigmaBeat.quarter_beat_timing`,
  `LeanPool.DensitySigmaBeat.sigma_design_attainment`,
  `LeanPool.DensitySigmaBeat.beat_threshold_iff`, `LeanPool.DensitySigmaBeat.alignment_attainment`,
  `LeanPool.DensitySigmaBeat.attainment_nonunique`,
  `LeanPool.DensitySigmaBeat.attainment_iff_initial`,
  `LeanPool.DensitySigmaBeat.impulse_attainment`,
  `LeanPool.DensitySigmaBeat.interference_power_exact_bounds`,
  `LeanPool.DensitySigmaBeat.falsification_wrong_sign_no_drift`,
  `LeanPool.DensitySigmaBeat.capstone_density_sigma_beat`
Tags: mathematical-physics, discrete-dynamics, beat, attainment
MSC: 70F99, 37N99
-/

/-!
## Midpoint update and relative returns

The midpoint derivation and return classification extend the pinned original Lean
development. The midpoint update uses Tau Ceti's Cayley equation for a rational
sector of nonzero width. For positive widths and nonzero initial relative phasor,
the relative trajectory is stationary at zero turn, returns every four steps
at either quarter turn, and is injective at all other turns.
-/
