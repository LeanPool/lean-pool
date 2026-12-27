/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BubbleNucleationBarrier.Attainment
public import LeanPool.BubbleNucleationBarrier.Basic
public import LeanPool.BubbleNucleationBarrier.Collapse
public import LeanPool.BubbleNucleationBarrier.Evolution
public import LeanPool.BubbleNucleationBarrier.Falsification
public import LeanPool.BubbleNucleationBarrier.Regimes

/-!
# Bubble nucleation barrier and nonnegative collapse

Source: url:https://github.com/malahydeal/lean-pool/tree/11c3febb3001498cd43c761eeb028d4bc04cb881/LeanPool/BubbleNucleationBarrier
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.BubbleNucleationBarrier.known_nucleation_relations`,
  `LeanPool.BubbleNucleationBarrier.barrier_is_maximum_on_nonneg_radius`,
  `LeanPool.BubbleNucleationBarrier.radius_sign_regimes`,
  `LeanPool.BubbleNucleationBarrier.deviation_evolution_closed_form`,
  `LeanPool.BubbleNucleationBarrier.energy_falls_along_evolution`,
  `LeanPool.BubbleNucleationBarrier.supercritical_growth_attainment`,
  `LeanPool.BubbleNucleationBarrier.subcritical_collapse_attainment`,
  `LeanPool.BubbleNucleationBarrier.critical_frozen_and_driven_attainment`,
  `LeanPool.BubbleNucleationBarrier.barrier_scaling_laws`,
  `LeanPool.BubbleNucleationBarrier.no_barrier_regimes`,
  `LeanPool.BubbleNucleationBarrier.laplace_pressure_threshold`,
  `LeanPool.BubbleNucleationBarrier.identification_from_critical_and_barrier`,
  `LeanPool.BubbleNucleationBarrier.identification_obstructions`,
  `LeanPool.BubbleNucleationBarrier.falsification_kill_criteria`,
  `LeanPool.BubbleNucleationBarrier.capstone_bubble_nucleation_barrier`,
  `LeanPool.BubbleNucleationBarrier.admissibleIter_eq_max`,
  `LeanPool.BubbleNucleationBarrier.admissible_energy_descent`,
  `LeanPool.BubbleNucleationBarrier.admissibleIter_zero_iff`,
  `LeanPool.BubbleNucleationBarrier.admissible_finite_extinction_iff`,
  `LeanPool.BubbleNucleationBarrier.admissible_supercritical_growth`,
  `LeanPool.BubbleNucleationBarrier.scheduled_radius_formula`,
  `LeanPool.BubbleNucleationBarrier.scheduled_extinction_iff`,
  `LeanPool.BubbleNucleationBarrier.scheduled_energy_descent`
Tags: mathematical-physics, nucleation, interface, falsification
MSC: 82B26, 35L05
-/

/-!
## Classical inputs and discrete model

The classical spherical surface–volume free energy has a quadratic surface
cost and a cubic volume gain. Absorbing geometric factors gives
b R² − a R³ with the declared coefficients.
[Gallo, Magaletti, and Casciola, section 2](https://doi.org/10.1017/jfm.2020.761)

The Young–Laplace pressure jump is 2γ/R across a single spherical interface
of positive radius.
[Bush, *Interfacial Phenomena*, lecture 5](https://ocw.mit.edu/courses/18-357-interfacial-phenomena-fall-2010/04759cfc15c79928ca9f72a18b3864dd_MIT18_357F10_lec_all.pdf#page=18)

The discrete candidate model stipulates the affine step R + h(3aR − 2b).
The admissible extension clips its radius at zero, giving finite extinction
below the barrier, strict energy descent at positive noncritical radii,
and agreement with the supercritical raw orbit.
[Original Lean source by Joe Bolle and Kai](https://github.com/malahydeal/lean-pool/tree/11c3febb3001498cd43c761eeb028d4bc04cb881/LeanPool/BubbleNucleationBarrier)

Joseph Bolle's Zenodo record (DOI 10.5281/zenodo.24525538, CC BY 4.0) and
Greg D. Partin's MIT-licensed C19 foundation are background references.
The Lean source is Apache-2.0.
-/

/-!
## Step schedules

For positive coefficients and a positive step schedule, the clipped radius has an exact
formula in terms of the cumulative product of the affine multipliers. This gives the
extinction test and preserves the strict energy descent criterion. The constant-step
raw orbit is a scalar instance of Tau Ceti's affine-iteration formula.
-/
