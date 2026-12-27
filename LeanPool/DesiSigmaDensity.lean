/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiSigmaDensity.Basic
public import LeanPool.DesiSigmaDensity.Coupled
public import LeanPool.DesiSigmaDensity.Evolution
public import LeanPool.DesiSigmaDensity.Falsification
public import LeanPool.DesiSigmaDensity.PhaseBeat
public import LeanPool.DesiSigmaDensity.WidthSector

/-!
# Exact moving-target width relaxation and a separate rational phase clock

Source: url:https://github.com/malahydeal/lean-pool/tree/d35062bedd16289789d765118d54aa8d2ed9de3b/LeanPool/DesiSigmaDensity
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.DesiSigmaDensity.iterState_width_tracking_error`,
  `LeanPool.DesiSigmaDensity.moving_target_unique_first_crossing`,
  `LeanPool.DesiSigmaDensity.moving_target_hit_and_cross`,
  `LeanPool.DesiSigmaDensity.declared_factor_bounds_attained`,
  `LeanPool.DesiSigmaDensity.width_iterate_error_closed_form`,
  `LeanPool.DesiSigmaDensity.density_iterate_error_closed_form`,
  `LeanPool.DesiSigmaDensity.width_no_finite_attainment`,
  `LeanPool.DesiSigmaDensity.trajectory_contraction_iterate`,
  `LeanPool.DesiSigmaDensity.evolve_invariant_interval_attained`,
  `LeanPool.DesiSigmaDensity.beat_phase_timing_mesh`,
  `LeanPool.DesiSigmaDensity.phase_cycle_attainment`,
  `LeanPool.DesiSigmaDensity.density_sector_no_finite_attainment`,
  `LeanPool.DesiSigmaDensity.targetWidth_sector_bounds_attained`,
  `LeanPool.DesiSigmaDensity.sector_share_bounds_attained`,
  `LeanPool.DesiSigmaDensity.sigma_not_derived_fence`,
  `LeanPool.DesiSigmaDensity.sigma_band_min_width`,
  `LeanPool.DesiSigmaDensity.specified_evolution_falsification`,
  `LeanPool.DesiSigmaDensity.desi_sigma_density_capstone`,
  `LeanPool.DesiSigmaDensity.coupled_moving_target_closed_form`,
  `LeanPool.DesiSigmaDensity.pinned_inputs_fixed_falsifier`,
  `LeanPool.DesiSigmaDensity.coupled_fixed_point_characterization`
Tags: mathematical-physics, cosmology, dynamical-systems
MSC: 85A40, 37N10
-/
/-!
## Timing sources

The 5.28 and 10.99 Gyr lookback endpoints come from Bolle's cosmic-time
table in Appendix D.2.3. Appendix D.2.2 lists the DESI-based observations,
and Appendix D.3.3 supplies the illustrative timing fit.
-/
