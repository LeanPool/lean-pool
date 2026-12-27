/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.ColdFrontMeasured.Attenuation
public import LeanPool.ColdFrontMeasured.Basic
public import LeanPool.ColdFrontMeasured.Falsification
public import LeanPool.ColdFrontMeasured.Intervals
public import LeanPool.ColdFrontMeasured.Precision
public import LeanPool.ColdFrontMeasured.SignDecisiveness

/-!
# Measured cold-front bounce: exact interval propagation, sign decisiveness, precision thresholds, attenuation identifiability, and joint falsification

Source: doi:10.5281/zenodo.25661461, url:https://github.com/malahydeal/lean-pool/tree/8125ad7c3a6c54b75df1f287990298f81613b1e7
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.ColdFrontMeasured.zOf_image_exact`,
  `LeanPool.ColdFrontMeasured.bounce_image_exact`,
  `LeanPool.ColdFrontMeasured.sign_decisive_pos_iff`,
  `LeanPool.ColdFrontMeasured.sign_decisive_neg_iff`, `LeanPool.ColdFrontMeasured.box_trichotomy`,
  `LeanPool.ColdFrontMeasured.a3667_measured_tight`,
  `LeanPool.ColdFrontMeasured.rxcj_measured_tight`,
  `LeanPool.ColdFrontMeasured.rounded_box_endpoints_not_observational`,
  `LeanPool.ColdFrontMeasured.rxcj_sign_not_determined`,
  `LeanPool.ColdFrontMeasured.rel_halfwidth_threshold`,
  `LeanPool.ColdFrontMeasured.rxcj_centre_bracket_certified`,
  `LeanPool.ColdFrontMeasured.rxcj_precision_threshold`,
  `LeanPool.ColdFrontMeasured.allocation_iff`, `LeanPool.ColdFrontMeasured.a3667_robustness`,
  `LeanPool.ColdFrontMeasured.attenuation_degeneracy`,
  `LeanPool.ColdFrontMeasured.coherent_diffuse_identifies`,
  `LeanPool.ColdFrontMeasured.rEff_image_exact`, `LeanPool.ColdFrontMeasured.measured_57_forces`,
  `LeanPool.ColdFrontMeasured.front_ordering`, `LeanPool.ColdFrontMeasured.capstone_measured_fronts`
Tags: mathematical-physics, scattering, interval-arithmetic, identifiability
MSC: 81Q05, 35P25
-/

/-!
## Overview

Candidate model only. Bounce is predicted, not
measured. This entry module publicly imports the
result modules. Published density and temperature
errors for A3667 (Vikhlinin, Markevitch & Murray 2001,
arXiv:astro-ph/0008496) and RXCJ0352.9+1941
(Sonkamble et al. 2024, arXiv:2404.19549; spectral
errors 90 percent confidence) are propagated through
the declared impedance law `R = (z - 1) / (z + 1)`,
`z = c * q`.

Error model: printed centres and errors are exact
decimal rationals, each `centre ± err` is a symmetric
closed hard interval, inputs are independent, and no
covariance, posterior, or confidence conversion is
claimed. Temperature-factor endpoints are rounded
outward. The closed boxes contain rational points satisfying
the observational squared-ratio constraints. The image,
corner and rectangle results are exact for the rounded boxes.
The bounds also apply to those rational observational points.
In particular A3667 endpoint `69/100` is not
observationally allowed, since `(69/100)^2 < 10/21`;
the exact rounded-box top is `36049/10000`, with
`3619/1000` a looser valid upper bound. RXCJ0352
centre statements use the certified satisfiable
bracket `763/1000 < q < 764/1000` around squared
ratio `201/345`, never an exact rational square root.

The C19 lattice foundation behind the declared law is
Greg D. Partin's C19Core construction (MIT-licensed,
background credit only; no C19Core code is imported
or copied, and no derivation from C19 dynamics is
claimed). Original code by Joseph Bolle and Kai is
Apache-2.0; the Zenodo deposit cited in the card is
CC BY 4.0 and is a distinct background record, not the
code license.
-/
