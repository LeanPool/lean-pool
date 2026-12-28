/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.ScaleBridge.Anchor
public import LeanPool.ScaleBridge.Dimensionless
public import LeanPool.ScaleBridge.Impedance
public import LeanPool.ScaleBridge.Replication
public import LeanPool.ScaleBridge.ThreeFront
public import LeanPool.ScaleBridge.UnitMonomials

/-!
# Scale identifiability under unit changes, replication, and affine loads

Source: url:https://github.com/malahydeal/lean-pool/tree/10fa81d0614dc3f2bfdfffe7b57282820d1a8c0d/LeanPool/ScaleBridge
Authors: Joseph Bolle
Status: verified
Main declarations: `LeanPool.ScaleBridge.unitMonomial_invariant_iff`,
  `LeanPool.ScaleBridge.homogeneous_zero_determined_by_ratio`,
  `LeanPool.ScaleBridge.dimensionless_cannot_recover_scale`,
  `LeanPool.ScaleBridge.density_invariant_iff`, `LeanPool.ScaleBridge.replication_doubling`,
  `LeanPool.ScaleBridge.carbon_anchor_conditional`, `LeanPool.ScaleBridge.mass_per_girth_cube`,
  `LeanPool.ScaleBridge.attenKw_self_similar`, `LeanPool.ScaleBridge.attenKw_grow`,
  `LeanPool.ScaleBridge.three_percent_iff`, `LeanPool.ScaleBridge.a3667_attenuated_below_57`,
  `LeanPool.ScaleBridge.rxcj_band`, `LeanPool.ScaleBridge.two_front_solve_unique`,
  `LeanPool.ScaleBridge.third_front_consistent_iff`,
  `LeanPool.ScaleBridge.one_front_underdetermined`, `LeanPool.ScaleBridge.bridge_characterization`,
  `LeanPool.ScaleBridge.ipr_bounds`, `LeanPool.ScaleBridge.scale_missing_obstruction`
Tags: mathematical-physics, scale-invariance, dimensional-analysis
MSC: 81Q05, 35P25
-/

/-!
## Mathematical overview

Original Lean formalization by Joseph Bolle, directed by
Joseph Bolle and produced with Kai (AI assistant). The Lean
code is licensed under Apache-2.0; see the project card.
Candidate model only. Claims only what Lean proves.

Degree-zero observables on pairs with nonzero second
coordinate are determined by ratios. Scale-invariant readouts
cannot uniformly recover the original quantity across scales.
With several independently rescaled units, a monomial is
invariant exactly when its exponent vector is in the kernel
of the dimension matrix.
replication determines girth from mass only after density
and shape are declared; signed impedance bounce `rSharp`
sees only an impedance ratio; `k*w` sees only width over
carrier wavelength; two distinct front widths identify
scale and offset in the declared linear load model, while
one front does not; and an anchor-chosen calibration
returning the anchor is an identity, not a prediction.
The physical scale remains missing.

Background only: Joseph Bolle, "The Scale Bridge Problem
in the Superfluid Bubble Universe: From Lattice Mass to
Physical Mass", Zenodo DOI 10.5281/zenodo.24612245. That
published PDF is CC BY 4.0 and is cited for background and
declared inputs only; this Lean development is original
and does not formalize the PDF as a whole.

The cold-front examples assume illustrative rational impedance
intervals. The observational background is Vikhlinin,
Markevitch and Murray 2001, ApJ 551, 160 for A3667 and
Sonkamble et al. 2024, arXiv:2404.19549 for RXCJ0352.9+1941.
The theorems give conditional bounce bounds for the illustrative
intervals.

`LeanPool.ScaleBridge` publicly imports the implementation.
The generated `LeanPool.ScaleBridge.Imports` index also imports
Submission and leaves Challenge available as an exercise.
-/
