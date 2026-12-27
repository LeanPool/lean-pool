/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Attainment
public import LeanPool.VortexCoreInterface.Basic
public import LeanPool.VortexCoreInterface.Evolution
public import LeanPool.VortexCoreInterface.Falsification
public import LeanPool.VortexCoreInterface.Interval
public import LeanPool.VortexCoreInterface.Regimes

/-!
# Vortex core interface: joint recovery and sampled turnover

Source: url:https://github.com/malahydeal/lean-pool/tree/12f1320558ddefab64c5d0b01817e2f3db0c7e6e/LeanPool/VortexCoreInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.VortexCoreInterface.core_profile_exact`,
  `LeanPool.VortexCoreInterface.peak_maximum`, `LeanPool.VortexCoreInterface.side_monotonicity`,
  `LeanPool.VortexCoreInterface.reciprocal_pair`,
  `LeanPool.VortexCoreInterface.width_identification`,
  `LeanPool.VortexCoreInterface.readout_threshold`,
  `LeanPool.VortexCoreInterface.circulation_fraction`,
  `LeanPool.VortexCoreInterface.interval_readout_bounds`,
  `LeanPool.VortexCoreInterface.interval_width_bounds`,
  `LeanPool.VortexCoreInterface.interval_common_width`,
  `LeanPool.VortexCoreInterface.angular_readout_attainment_iff`,
  `LeanPool.VortexCoreInterface.joint_angular_bands_feasible`,
  `LeanPool.VortexCoreInterface.joint_angular_bands_unknown_coefficient`,
  `LeanPool.VortexCoreInterface.evolution_closed_form`,
  `LeanPool.VortexCoreInterface.sampled_speed_comparison`,
  `LeanPool.VortexCoreInterface.sampled_turnover`,
  `LeanPool.VortexCoreInterface.sampled_peak_localized_under_error`,
  `LeanPool.VortexCoreInterface.phase_accumulation`,
  `LeanPool.VortexCoreInterface.tolerance_attainment`,
  `LeanPool.VortexCoreInterface.finite_arrival_obstruction`,
  `LeanPool.VortexCoreInterface.driven_attainment`, `LeanPool.VortexCoreInterface.core_regimes`,
  `LeanPool.VortexCoreInterface.scaling_regimes`,
  `LeanPool.VortexCoreInterface.degeneracy_obstruction`,
  `LeanPool.VortexCoreInterface.falsification_kill_criteria`,
  `LeanPool.VortexCoreInterface.capstone_vortex_core_interface`
Tags: mathematical-physics, interface, falsification
MSC: 76B47, 76F10
-/

/-! ## Observations and sampled turnover

The rational normalization of Burnham–Hallock uses circulation 2πG and core radius sigma.
Its standard continuous velocity reaches a maximum at the core radius. The observation
results characterize which positive angular bands admit a shared positive rational core
and which inverse endpoints correspond to a physical width. Joint recovery also allows
the circulation coefficient to vary, giving exact compatible widths and coefficients.

A positive affine ramp can skip the continuous maximum. The product of two consecutive
radii decides the sign of the sampled speed change. The first pair whose product reaches
the squared core radius starts at a sampled maximum and ties exactly at the threshold.
The observed peak lies in the turnover pair when the model gaps from its first sample
to the immediate outside neighbors exceed twice the uniform observation error bound.
The left gap is required only when there is a preceding sample.
-/
