/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiOscillation.Basic
public import LeanPool.DesiOscillation.Beat
public import LeanPool.DesiOscillation.ChiSquared
public import LeanPool.DesiOscillation.Falsification
public import LeanPool.DesiOscillation.Identifiability

/-!
# DESI two-frequency oscillation readout: beat correction, chi-squared drift and penalty thresholds, identifiability, and falsification bands

Source: url:https://github.com/malahydeal/lean-pool/tree/01ab1bdc0af76e4e6a823cf85b4f913f1c3e5f52/LeanPool/DesiOscillation
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.DesiOscillation.declared_factor_bounds`,
  `LeanPool.DesiOscillation.span_under_half_period`, `LeanPool.DesiOscillation.beatPeriod_interval`,
  `LeanPool.DesiOscillation.beat_stated_correction`, `LeanPool.DesiOscillation.beat_rounding_box`,
  `LeanPool.DesiOscillation.beatPeriod_short_shift_bound`,
  `LeanPool.DesiOscillation.beat_spread_across_fits`,
  `LeanPool.DesiOscillation.chi2Pairs_perturb_bound`,
  `LeanPool.DesiOscillation.chi2Pairs_separation_bound`,
  `LeanPool.DesiOscillation.chi2_ordering_drift_robust`,
  `LeanPool.DesiOscillation.penalty_threshold_one_frequency`,
  `LeanPool.DesiOscillation.aic_reversal`, `LeanPool.DesiOscillation.two_epoch_unique_iff`,
  `LeanPool.DesiOscillation.recovery_error_bound`, `LeanPool.DesiOscillation.aliasing_at_samples`,
  `LeanPool.DesiOscillation.period1_band_min_width`, `LeanPool.DesiOscillation.desi_capstone_fence`
Tags: mathematical-physics, cosmology, identifiability
MSC: 85A40, 62F10
-/

/-!
# DesiOscillation: elementary two-frequency readout, identifiability,
# sensitivity, and penalty thresholds

Original Lean formalization by Joseph Bolle with Kai (AI
assistant), released under Apache-2.0 as in the file headers.
Candidate model only. Claims only what Lean proves.

The elementary model is the rational readout factor
`1 + a1 * s1 + a2 * s2`, where the sine values `s1, s2` are
abstract rationals in `[-1, 1]` and the waveform in the
aliasing result is an abstract periodic `w : Rat -> Rat`. No
trigonometry, DESI data, likelihood, or covariance is entered,
and no fit is recomputed in Lean. The amplitudes, periods,
frequencies, phases, data span, and chi-squared values are
declared rounded constants taken as stated fit inputs, not
derived here and not a DESI Collaboration fit: DESI DR2
supplied the BAO measurements behind the eight stated `H(z)`
points, Joseph Bolle's prediction note (Zenodo DOI
10.5281/zenodo.24614099, a CC BY published PDF cited for
background only) records the stated two-frequency fit and its
support-note chi-squared version, Planck 2018 supplied the
baseline parameters and sound horizon used upstream in that
fit, and the one-frequency comparator is Velasquez's model as
refit in the stated analysis. The CC BY license of the
prediction-note PDF is distinct from the Apache-2.0 license
of this original Lean source.

Beyond the declared-constant arithmetic, the analysis proves
two-epoch identifiability exactly when the sine determinant
is nonzero, with recovery-error propagation through the
inverse determinant; beat-period sensitivity and rounding-box
interval propagation; chi-squared perturbation and separation
bounds; and exact penalty thresholds at which the
two-frequency score stops winning, including the AIC and
reduced-chi-squared reversals. The fences are headline
theorems, collected in `desi_capstone_fence`.

Entry point: `LeanPool.DesiOscillation`.
-/
