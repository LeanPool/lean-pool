/-
Copyright (c) 2026 SigmaGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SigmaGeometry.Basic
public import LeanPool.SigmaGeometry.Carbon
public import LeanPool.SigmaGeometry.Geometry
public import LeanPool.SigmaGeometry.Healing
public import LeanPool.SigmaGeometry.Normalization
public import LeanPool.SigmaGeometry.Obstruction
public import LeanPool.SigmaGeometry.ShellAction

/-!
# Sigma shell quadratic form, normalization, and conditional length bounds

Source: url:https://github.com/malahydeal/lean-pool/tree/86d423305d3a38ef6d9e1106945791cb2205d11a/LeanPool/SigmaGeometry
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.SigmaGeometry.shell_action_normalization`,
  `LeanPool.SigmaGeometry.gap_factor`, `LeanPool.SigmaGeometry.weighted_eq_count_iff_mean`,
  `LeanPool.SigmaGeometry.twoClass_eq_count_iff`,
  `LeanPool.SigmaGeometry.interpShare_eq_candidate_iff`,
  `LeanPool.SigmaGeometry.sector_ratio_le_tangent`,
  `LeanPool.SigmaGeometry.sector_ratio_lt_candidate`,
  `LeanPool.SigmaGeometry.compensated_eq_candidate_impossible`,
  `LeanPool.SigmaGeometry.stiffness_forced_iff`, `LeanPool.SigmaGeometry.mass_sq_forced_iff`,
  `LeanPool.SigmaGeometry.softened_ratio_forced_iff`, `LeanPool.SigmaGeometry.xi_real_enclosures`,
  `LeanPool.SigmaGeometry.sigma_conditional_sector_below_candidate`,
  `LeanPool.SigmaGeometry.rSharp_signed_eq_3pct_iff`,
  `LeanPool.SigmaGeometry.carbon_spacing_cbrt_bounds`, `LeanPool.SigmaGeometry.two_front_unique`
Tags: mathematical-physics, lattice-geometry, obstruction
MSC: 81Q05, 82B20
-/

/-! ## Project scope

Rational shell geometry and conditional real enclosures.
-/
