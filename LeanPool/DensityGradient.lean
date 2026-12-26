/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.DensityGradient.Stability

/-!
# Density-gradient sector masses and compensated C19 splitting

Source: doi:10.5281/zenodo.25661461, url:https://github.com/malahydeal/lean-pool/tree/5cf9621b9fbc994c2c14eaead206e00bdbb7da78/LeanPool/DensityGradient
Authors: Joseph Bolle
Status: verified
Main declarations: `LeanPool.DensityGradient.sectorA_lab`,
  `LeanPool.DensityGradient.no_constant_mass`, `LeanPool.DensityGradient.gradTerm_const`,
  `LeanPool.DensityGradient.D_stiffness`, `LeanPool.DensityGradient.compensation_nonneg_iff`,
  `LeanPool.DensityGradient.compFpp_pos_low`, `LeanPool.DensityGradient.splitting_stable`,
  `LeanPool.DensityGradient.no_common_freq_step`, `LeanPool.DensityGradient.two_boundaries`
Tags: mathematical-physics, dirac, density
MSC: 81Q05, 35P25
-/
