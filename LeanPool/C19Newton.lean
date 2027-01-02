/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Newton.ActionCenterBridge
public import LeanPool.C19Newton.IndependentNewtonianTarget
public import LeanPool.C19Newton.PacketResponse
public import LeanPool.C19Newton.Release

/-!
# Native C19 clock response, center acceleration and material-current obstructions

Source: url:https://github.com/gpartin/LeanNewtonDerivation/tree/efbbd369ba485559e8657b9c556250c38c4c6f6b
Authors: G. D. Partin
Status: verified
Main declarations: `LeanNewton.action_phase_charge_first_moment_increment`,
  `LeanNewton.action_centered_center_acceleration_eq_outward_moment_variation`,
  `LeanNewton.radial_limit`, `LeanNewton.measured_slope`, `LeanNewton.far_release`,
  `LeanNewton.two_site_clock_sector_does_not_determine_action_moment`,
  `LeanNewton.two_site_phase_family_not_closed_one_step`,
  `LeanNewton.two_site_action_update_inward_current_witness`,
  `LeanNewton.center_acceleration_inverse_square_of_clock_response`,
  `LeanNewton.native_point_readout_to_independent_kernel`,
  `LeanNewton.native_clock_contrast_to_independent_kernel`,
  `LeanNewton.independent_clock_short_baseline_limit`,
  `LeanNewton.unit_axis_native_independent_witness`
Tags: mathematical-physics, lattice-dynamics, discrete-continuity
MSC: 39A14, 81T25
-/
