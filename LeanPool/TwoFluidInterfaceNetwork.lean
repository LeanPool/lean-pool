/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TwoFluidInterfaceNetwork.Attainment
public import LeanPool.TwoFluidInterfaceNetwork.Basic
public import LeanPool.TwoFluidInterfaceNetwork.Contact
public import LeanPool.TwoFluidInterfaceNetwork.Evolution
public import LeanPool.TwoFluidInterfaceNetwork.Falsification
public import LeanPool.TwoFluidInterfaceNetwork.Regimes

/-!
# Two-fluid interface network: opposing fluxes, equilibrium sigma

Source: url:https://github.com/malahydeal/lean-pool/tree/41785ba433602b27fe04d8a2695ab233e7242b19/LeanPool/TwoFluidInterfaceNetwork
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.TwoFluidInterfaceNetwork.interface_velocity_law`,
  `LeanPool.TwoFluidInterfaceNetwork.reflection_readout_and_inversion`,
  `LeanPool.TwoFluidInterfaceNetwork.width_step_deviation`,
  `LeanPool.TwoFluidInterfaceNetwork.width_closed_form`,
  `LeanPool.TwoFluidInterfaceNetwork.position_evolution_closed_form`,
  `LeanPool.TwoFluidInterfaceNetwork.gap_evolution_closed_form`,
  `LeanPool.TwoFluidInterfaceNetwork.width_equilibrium_attainment`,
  `LeanPool.TwoFluidInterfaceNetwork.width_finite_arrival_characterization`,
  `LeanPool.TwoFluidInterfaceNetwork.driven_attainment`,
  `LeanPool.TwoFluidInterfaceNetwork.position_target_attainment`,
  `LeanPool.TwoFluidInterfaceNetwork.compression_regimes`,
  `LeanPool.TwoFluidInterfaceNetwork.gap_collision_regimes`,
  `LeanPool.TwoFluidInterfaceNetwork.sigma_identification_and_obstruction`,
  `LeanPool.TwoFluidInterfaceNetwork.falsification_kill_criteria`,
  `LeanPool.TwoFluidInterfaceNetwork.capstone_two_fluid_interface_network`,
  `LeanPool.TwoFluidInterfaceNetwork.gap_nonpos_iff_firstContact_le`,
  `LeanPool.TwoFluidInterfaceNetwork.gap_eq_zero_iff_crossing_time`,
  `LeanPool.TwoFluidInterfaceNetwork.contactWidth_closed_form`,
  `LeanPool.TwoFluidInterfaceNetwork.contactWidth_nonneg`,
  `LeanPool.TwoFluidInterfaceNetwork.contactWidth_lt_free_spreading_iff`
Tags: mathematical-physics, interface, two-fluid, falsification
MSC: 85A05, 37N10
-/

/-!
## Model scope

In the strictly closing two-interface model the rear interface is faster. The natural ceiling
of the rational crossing time is the first nonpositive sampled gap. An exact meeting occurs
when that time equals a sampled tick. Width spreads freely until contact. Compression also
acts on updates that start at a nonpositive gap. For positive initial width, nonnegative
spreading and 0 < c ≤ 1, the first deficit relative to free spreading occurs one tick after
first sampled contact. The model uses the affine interface trajectories and BounceInterface’s
reflection and energy laws as background.

Joe Bolle and Kai developed the original rational model. Its single-switch extension uses the
sampled gap to detect contact through width observations.
-/
