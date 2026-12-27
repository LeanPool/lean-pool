/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Bounds
public import LeanPool.BounceInterface.BoundaryScatter
public import LeanPool.BounceInterface.C19
public import LeanPool.BounceInterface.CoherentStack
public import LeanPool.BounceInterface.CoherentTransfer
public import LeanPool.BounceInterface.ColdFront
public import LeanPool.BounceInterface.Lattice
public import LeanPool.BounceInterface.LatticeScattering
public import LeanPool.BounceInterface.MeasuredColdFront
public import LeanPool.BounceInterface.Predictions
public import LeanPool.BounceInterface.RationalPredictions
public import LeanPool.BounceInterface.Slab

/-!
# Sharp-interface bounce coefficient, energy, bounds, and lattice flux balance

Source: doi:10.5281/zenodo.25661461, url:https://github.com/malahydeal/superfluid-bubble-python-tests/blob/54472908ea1ccf9c5faa7fa5bf71116caa650c51/Bounce.lean
Authors: Joseph Bolle
Status: verified
Main declarations: `LeanPool.BounceInterface.Coherent.stack_append`,
  `LeanPool.BounceInterface.Coherent.stack_scattering`,
  `LeanPool.BounceInterface.Coherent.single_layer_reflection_zero_iff`,
  `LeanPool.BounceInterface.lattice_step_scattering`,
  `LeanPool.BounceInterface.lattice_reflection_finite_wavelength`,
  `LeanPool.BounceInterface.matching_unique`, `LeanPool.BounceInterface.energy_conservation`,
  `LeanPool.BounceInterface.reflect_swap`, `LeanPool.BounceInterface.slab_zero_thickness`,
  `LeanPool.BounceInterface.series_energy_conservation`,
  `LeanPool.BounceInterface.step_bounce_eq_reflect`,
  `LeanPool.BounceInterface.prediction_contrast_390`, `LeanPool.BounceInterface.prediction_a3667`,
  `LeanPool.BounceInterface.a3667_sign_stable`,
  `LeanPool.BounceInterface.rxcj0352_sign_not_determined`,
  `LeanPool.BounceInterface.rFromZRatio_lipschitz`, `LeanPool.BounceInterface.telescoping`,
  `LeanPool.BounceInterface.PreparedStep.board`, `LeanPool.BounceInterface.a3667_measured_box`,
  `LeanPool.BounceInterface.rxcj_measured_box`,
  `LeanPool.BounceInterface.a3667_measured_sign_decisive`,
  `LeanPool.BounceInterface.rxcj_measured_sign_not_determined`,
  `LeanPool.BounceInterface.a3667_rEff_lt_57`,
  `LeanPool.BounceInterface.measured_57_forces_above_box`,
  `LeanPool.BounceInterface.a3667_measured_rEff_lt_57`,
  `LeanPool.BounceInterface.stackOf_flux_conservation`,
  `LeanPool.BounceInterface.quarter_wave_antireflection`,
  `LeanPool.BounceInterface.lattice_step_matching_flux`,
  `LeanPool.BounceInterface.lattice_step_no_total_reflection`
Tags: mathematical-physics, scattering, interface
MSC: 81Q05, 35P25
-/
