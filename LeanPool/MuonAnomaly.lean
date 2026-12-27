/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonAnomaly.Basic
public import LeanPool.MuonAnomaly.Falsification
public import LeanPool.MuonAnomaly.Intervals
public import LeanPool.MuonAnomaly.Modes
public import LeanPool.MuonAnomaly.Overshoot

/-!
# Identifiability and coupling bounds in a declared linear muon-anomaly model

Source: url:https://github.com/malahydeal/lean-pool/tree/418e5b1b80872371bea054c830d2c66a49ac1af7/LeanPool/MuonAnomaly
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.MuonAnomaly.shift_eq_zero_iff`,
  `LeanPool.MuonAnomaly.any_target_reachable`, `LeanPool.MuonAnomaly.kappa_one_overshoot`,
  `LeanPool.MuonAnomaly.kappa_forced_by_residual`, `LeanPool.MuonAnomaly.kappa_interval_attained`,
  `LeanPool.MuonAnomaly.residual_gap_kappa_disjoint`,
  `LeanPool.MuonAnomaly.hvp_gap_arithmetic_obstruction`,
  `LeanPool.MuonAnomaly.shift_interval_exact_fixed_eps`,
  `LeanPool.MuonAnomaly.error_propagation_bound`,
  `LeanPool.MuonAnomaly.tolerance_obstruction_kappa_one`,
  `LeanPool.MuonAnomaly.kappa_small_of_small_residual`,
  `LeanPool.MuonAnomaly.declared_box_excludes_kappa_one`,
  `LeanPool.MuonAnomaly.electron_sync_obstruction`, `LeanPool.MuonAnomaly.two_bin_difference`,
  `LeanPool.MuonAnomaly.capstone_kappa_obstruction`
Tags: mathematical-physics, muon, identifiability
MSC: 81Q05, 35P25
-/

/-! ## Model and source

Joe Bolle and Kai wrote this Apache-2.0 formalization. Bolle's CC BY 4.0
paper describes the candidate linear density model. Its `DensitySectors.lean`
attachment treats a separate construction on Greg D. Partin's C19 lattice.

The formal model takes `delta_a = kappa * 6931 * eps` in units of `10^-11`.
See `LeanPool.MuonAnomaly.Basic` for the White Paper values and the distinction
between the paper's maximum-amplitude estimate and the positive instantaneous
perturbation used in the comparisons. The candidate coupling and the phase
are inputs. The coupling intervals for the two declared targets are disjoint
on that positive box. The synchronous electron result requires the declared
exact mass-squared scaling.
-/
