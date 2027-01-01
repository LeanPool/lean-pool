/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Talbot.Controls
public import LeanPool.C19Talbot.SpatialRate
public import LeanPool.C19Talbot.TauCetiGaussPhase

/-!
# Fractional Talbot revivals on a cubic lattice

Source: url:https://github.com/gpartin/LeanTalbotDerivation/tree/1a747f09e381de0f6479f3cd3bbd06c3958e70e8
Authors: G. D. Partin
Status: verified
Main declarations: `C19Talbot.gaussWeight_odd_normSq`, `C19Talbot.gaussWeight_even_normSq`,
  `C19Talbot.even_nonzero_weight_count`, `C19Talbot.native_spatial_rational_revival`,
  `C19Talbot.native_spatial_quarter_revival`, `C19Talbot.tau_completed_square_center`,
  `C19Talbot.tau_odd_native_weight_phase`, `C19Talbot.tau_third_native_phase`,
  `C19Talbot.native_tau_odd_gauss_revival`, `C19Talbot.native_tau_odd_spatial_revival`
Tags: mathematical-physics, quantum-dynamics, fourier-analysis
MSC: 81Q05, 39A14
-/
