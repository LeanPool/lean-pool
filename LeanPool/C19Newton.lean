/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Newton.ActionCenterBridge
public import LeanPool.C19Newton.PacketResponse
public import LeanPool.C19Newton.Release

/-!
# Native C19 clock response, center acceleration and material-current obstructions

Source: url:https://github.com/gpartin/LeanNewtonDerivation/tree/6498d0d098fa7bd4f2689345f05f401d1e7dc9da
Authors: G. D. Partin
Status: verified
Main declarations: `LeanNewton.action_phase_charge_first_moment_increment`,
  `LeanNewton.action_centered_center_acceleration_eq_outward_moment_variation`,
  `LeanNewton.radial_limit`, `LeanNewton.measured_slope`, `LeanNewton.far_release`,
  `LeanNewton.two_site_clock_sector_does_not_determine_action_moment`,
  `LeanNewton.two_site_phase_family_not_closed_one_step`,
  `LeanNewton.two_site_action_update_inward_current_witness`,
  `LeanNewton.two_site_action_update_current_moment_variation_zero`,
  `LeanNewton.center_acceleration_inverse_square_of_clock_response`
Tags: mathematical-physics, lattice-dynamics, discrete-continuity
MSC: 39A14, 81T25
-/
