/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ToomreDiskInterface.Attainment
public import LeanPool.ToomreDiskInterface.Basic
public import LeanPool.ToomreDiskInterface.Evolution
public import LeanPool.ToomreDiskInterface.Falsification
public import LeanPool.ToomreDiskInterface.Interval
public import LeanPool.ToomreDiskInterface.Regimes

/-!
# Toomre disk interface: finite unstable band and width elimination

Source: url:https://github.com/malahydeal/lean-pool/tree/3e6fbc65db74b2cc6dd034409e3fef79bb413358/LeanPool/ToomreDiskInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.ToomreDiskInterface.joint_disk_readouts_iff_constraints`,
  `LeanPool.ToomreDiskInterface.joint_width_feasibility_iff`,
  `LeanPool.ToomreDiskInterface.joint_width_endpoint_iff`,
  `LeanPool.ToomreDiskInterface.disk_profile_exact`,
  `LeanPool.ToomreDiskInterface.dispersion_minimum`,
  `LeanPool.ToomreDiskInterface.stability_threshold`, `LeanPool.ToomreDiskInterface.unstable_band`,
  `LeanPool.ToomreDiskInterface.monotonicity_readouts`,
  `LeanPool.ToomreDiskInterface.cross_readout_consistency`,
  `LeanPool.ToomreDiskInterface.width_elimination`,
  `LeanPool.ToomreDiskInterface.interval_peak_bounds`,
  `LeanPool.ToomreDiskInterface.interval_min_bounds`,
  `LeanPool.ToomreDiskInterface.interval_common_width`,
  `LeanPool.ToomreDiskInterface.evolution_closed_form`,
  `LeanPool.ToomreDiskInterface.accumulation_bounds`,
  `LeanPool.ToomreDiskInterface.tolerance_attainment`,
  `LeanPool.ToomreDiskInterface.finite_arrival_obstruction`,
  `LeanPool.ToomreDiskInterface.driven_attainment`, `LeanPool.ToomreDiskInterface.disk_regimes`,
  `LeanPool.ToomreDiskInterface.scaling_regimes`,
  `LeanPool.ToomreDiskInterface.degeneracy_obstruction`,
  `LeanPool.ToomreDiskInterface.falsification_kill_criteria`,
  `LeanPool.ToomreDiskInterface.capstone_toomre_disk_interface`
Tags: mathematical-physics, interface, falsification
MSC: 85A15, 76E05
-/

/-!
## Model and scope

The local axisymmetric dispersion law for a razor-thin gaseous disk,
reviewed by Paardekooper and Johansen, supplies the classical minimum
and Toomre threshold. The candidate interface width changes the effective
dispersion squared by its square.

The joint readout bands impose linear constraints on positive dispersion.
An endpoint or marginal dispersion represents a physical width in the
rational model when the corresponding gap from the sharp dispersion
squared is a rational square. The dispersion ramp produces a varying
drive. The modal energy recurrence uses a separate constant drive.

[Giant Planet Formation and Migration](https://doi.org/10.1007/s11214-018-0472-y)
-/
