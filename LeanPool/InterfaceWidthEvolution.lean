/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceWidthEvolution.Attainment
public import LeanPool.InterfaceWidthEvolution.Basic
public import LeanPool.InterfaceWidthEvolution.Evolution
public import LeanPool.InterfaceWidthEvolution.Falsification
public import LeanPool.InterfaceWidthEvolution.Regimes

/-!
# Scalar interface filter: energy, spike and periodic responses, and width identification

Source: url:https://github.com/malahydeal/lean-pool/tree/d1b3f33f587202cc044913599e61b1f7fde03761/LeanPool/InterfaceWidthEvolution
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.InterfaceWidthEvolution.evolution_linear_contraction`,
  `LeanPool.InterfaceWidthEvolution.causality_and_bounds`,
  `LeanPool.InterfaceWidthEvolution.energy_balance_storage_dissipation`,
  `LeanPool.InterfaceWidthEvolution.sharp_output_error_energy`,
  `LeanPool.InterfaceWidthEvolution.sharp_coefficients_derived`,
  `LeanPool.InterfaceWidthEvolution.peak_reflection_attenuation`,
  `LeanPool.InterfaceWidthEvolution.train_amplitude_sum_preserved`,
  `LeanPool.InterfaceWidthEvolution.reflected_energy_attenuation`,
  `LeanPool.InterfaceWidthEvolution.steady_mode_attained`,
  `LeanPool.InterfaceWidthEvolution.oscillatory_mode_attenuated`,
  `LeanPool.InterfaceWidthEvolution.sign_and_range_regimes`,
  `LeanPool.InterfaceWidthEvolution.sharp_limit_recovery`,
  `LeanPool.InterfaceWidthEvolution.wide_interface_limit`,
  `LeanPool.InterfaceWidthEvolution.identifiability_kw`,
  `LeanPool.InterfaceWidthEvolution.falsification_kill_criteria`,
  `LeanPool.InterfaceWidthEvolution.capstone_interface_width_evolution`
Tags: mathematical-physics, wave-equation, interface, falsification
MSC: 35L05, 82B20
-/

/-! ## Model and scope

The declared rational input `q = k * w` sets the retention `q / (1 + q)`
of a scalar filter. BounceInterface supplies the sharp coefficients that convert
the updated state into reflected and transmitted amplitudes. The exact energy
balance includes the change in layer storage and a nonnegative dissipation term.

A zero-state spike produces the geometric train and the quantitative
small- and large-`q` peak bounds. An equilibrium constant stream retains
the sharp output for every width. The initialized alternating orbit
has amplitude factor `1 / (1 + 2 * q)`. Width identification uses the
zero-state spike and a known nonzero sharp reference amplitude.

CoupledWaveReflection supplies the two-sided sharp matching used here. For arbitrary
incident samples, the squared outgoing error from the sharp law equals the retention
factor times cumulative dissipation and is bounded by the incident first-difference
energy times the squared width. Physical realization by a graded interface remains open.
-/

/-! The attained spike peak uses the static BounceInterface attenuation function. -/
