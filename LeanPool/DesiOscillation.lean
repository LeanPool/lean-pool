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
