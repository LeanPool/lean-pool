/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcBeamEvolution.Attainment
public import LeanPool.AgcBeamEvolution.Basic
public import LeanPool.AgcBeamEvolution.Evolution
public import LeanPool.AgcBeamEvolution.Falsification
public import LeanPool.AgcBeamEvolution.Injection
public import LeanPool.AgcBeamEvolution.RecoveryWindow

/-!
# Beam dilution and robust squared-SNR windows in an affine model

Source: url:https://github.com/malahydeal/lean-pool/tree/6c63980d4db694ef9381b36bde22ce1e29407d46/LeanPool/AgcBeamEvolution
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.AgcBeamEvolution.robust_snr_window_iff`,
  `LeanPool.AgcBeamEvolution.snr_failure_between`,
  `LeanPool.AgcBeamEvolution.margin_and_snr_disagree`,
  `LeanPool.AgcBeamEvolution.evolve_closed_form`,
  `LeanPool.AgcBeamEvolution.cross_invariant_evolve`,
  `LeanPool.AgcBeamEvolution.dilution_step_difference`,
  `LeanPool.AgcBeamEvolution.dilution_evolve_monotone`, `LeanPool.AgcBeamEvolution.step_invertible`,
  `LeanPool.AgcBeamEvolution.dilution_attainment_iff`,
  `LeanPool.AgcBeamEvolution.driven_dilution_attainment`,
  `LeanPool.AgcBeamEvolution.attainment_nonunique`,
  `LeanPool.AgcBeamEvolution.half_dilution_attainment`,
  `LeanPool.AgcBeamEvolution.driven_flux_attainment`,
  `LeanPool.AgcBeamEvolution.injection_margin_evolution`,
  `LeanPool.AgcBeamEvolution.snr_threshold_evolve_iff`,
  `LeanPool.AgcBeamEvolution.dilution_threshold_iff`,
  `LeanPool.AgcBeamEvolution.impossible_attainments`,
  `LeanPool.AgcBeamEvolution.capstone_beam_evolution`
Tags: mathematical-physics, astrophysics, discrete-dynamics, attainment
MSC: 85A99, 39A99
-/

/-!
The [December 26 support record](https://doi.org/10.5281/zenodo.25661461) reports
the g-band injection fractions used to encode the four 60-trial face-on cells.
The time-varying beam and flux laws describe the specified rational model.
The state-wise strict squared-SNR test has an exact finite-window certificate
under an affine ceiling on noise variance times area. The original source
includes the fixed-noise failure window. The earlier [AgcDarkGalaxy proof library]
supplied division, unit-fraction, and square proofs.

[AgcDarkGalaxy proof library]: https://github.com/LeanPool/lean-pool/blob/ca226f8e02dce51b76197bd74c0cf7b129d83eee/LeanPool/AgcDarkGalaxy/Basic.lean
-/
