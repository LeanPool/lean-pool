/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiscreteSoliton.Basic
public import LeanPool.DiscreteSoliton.Energy
public import LeanPool.DiscreteSoliton.Falsification
public import LeanPool.DiscreteSoliton.Stationary
public import LeanPool.DiscreteSoliton.Tail

/-!
# Rational stationary DNLS branches, finite tail bounds, and prescribed-profile energies

Source: url:https://github.com/malahydeal/lean-pool/tree/b2f96cde2973af6633306dde2b18293c4151b3e2/LeanPool/DiscreteSoliton
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.DiscreteSoliton.amplitude_width_sym`,
  `LeanPool.DiscreteSoliton.antisym_branch`, `LeanPool.DiscreteSoliton.focusing_existence_regime`,
  `LeanPool.DiscreteSoliton.rational_symmetric_dimer_iff`,
  `LeanPool.DiscreteSoliton.asymmetric_dimer_characterization`,
  `LeanPool.DiscreteSoliton.rational_asymmetric_dimer_iff`,
  `LeanPool.DiscreteSoliton.geometric_tail_linear`, `LeanPool.DiscreteSoliton.tail_band_exclusion`,
  `LeanPool.DiscreteSoliton.nonlinear_geometric_obstruction`,
  `LeanPool.DiscreteSoliton.tail_decay_induction`,
  `LeanPool.DiscreteSoliton.recurrence_tail_step_bound`,
  `LeanPool.DiscreteSoliton.norm_energy_identity_dimer`,
  `LeanPool.DiscreteSoliton.finite_chain_identity`,
  `LeanPool.DiscreteSoliton.prescribed_profile_energy_difference`,
  `LeanPool.DiscreteSoliton.nonzero_site_profile_not_stationary`,
  `LeanPool.DiscreteSoliton.stability_slope_criterion`
Tags: mathematical-physics, lattice, nonlinear-waves
MSC: 37K40, 82B20
-/

/-!
## Discrete stationary model

The implementation treats rational stationary branches, finite-window estimates,
and prescribed-profile energies. The project aggregate includes the checked exercises.
-/
