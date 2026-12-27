/-
Copyright (c) 2026 AgcDarkGalaxy contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcDarkGalaxy.ApertureIdentification
public import LeanPool.AgcDarkGalaxy.Basic
public import LeanPool.AgcDarkGalaxy.BeamAndMass
public import LeanPool.AgcDarkGalaxy.Falsification
public import LeanPool.AgcDarkGalaxy.InjectionRecovery
public import LeanPool.AgcDarkGalaxy.SurfaceBrightness

/-!
# AGC 322753 rational brightness cuts and two-aperture identifiability

Source: url:https://github.com/malahydeal/lean-pool/tree/ca226f8e02dce51b76197bd74c0cf7b129d83eee/LeanPool/AgcDarkGalaxy
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.AgcDarkGalaxy.two_apertures_identify`,
  `LeanPool.AgcDarkGalaxy.projected_threshold_iff`,
  `LeanPool.AgcDarkGalaxy.declared_inputs_consistent`,
  `LeanPool.AgcDarkGalaxy.surface_brightness_scaling`,
  `LeanPool.AgcDarkGalaxy.detection_threshold_iff`, `LeanPool.AgcDarkGalaxy.sb_nonidentifiability`,
  `LeanPool.AgcDarkGalaxy.inclination_projection_bounds`,
  `LeanPool.AgcDarkGalaxy.aperture_snr_scaling`,
  `LeanPool.AgcDarkGalaxy.completeness_grid_radius_dependence`,
  `LeanPool.AgcDarkGalaxy.completeness_bounds`, `LeanPool.AgcDarkGalaxy.beam_dilution_bounds`,
  `LeanPool.AgcDarkGalaxy.beam_intersection_geometry`,
  `LeanPool.AgcDarkGalaxy.hi_to_stellar_lower_bound`,
  `LeanPool.AgcDarkGalaxy.dynamical_and_relhic_fences`,
  `LeanPool.AgcDarkGalaxy.pinpoint_search_area_shrink`,
  `LeanPool.AgcDarkGalaxy.deterministic_detection_thresholds`,
  `LeanPool.AgcDarkGalaxy.agc_capstone_fence`,
  `LeanPool.AgcDarkGalaxy.followup_scenario_comparisons`
Tags: mathematical-physics, identifiability, astrophysics
MSC: 85A99, 62P35
-/

/-!
The [December 26 support record](https://doi.org/10.5281/zenodo.25661461) records the
g-band aperture photometry and the 60-trial injection grid. The aperture readings are
rounded to two decimals, and grid calculations describe the reported trial fractions.
-/
