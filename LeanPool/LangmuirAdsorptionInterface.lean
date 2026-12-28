/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LangmuirAdsorptionInterface.Attainment
public import LeanPool.LangmuirAdsorptionInterface.Basic
public import LeanPool.LangmuirAdsorptionInterface.Evolution
public import LeanPool.LangmuirAdsorptionInterface.Falsification
public import LeanPool.LangmuirAdsorptionInterface.Interval
public import LeanPool.LangmuirAdsorptionInterface.Regimes

/-!
# Langmuir adsorption interface: width-softened competitive coverage

Source: url:https://github.com/malahydeal/lean-pool/tree/868882862f5f16b862a3fe22f91b521090a2f1f9/LeanPool/LangmuirAdsorptionInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.LangmuirAdsorptionInterface.coverage_profile_exact`,
  `LeanPool.LangmuirAdsorptionInterface.half_coverage_threshold`,
  `LeanPool.LangmuirAdsorptionInterface.selectivity_exact`,
  `LeanPool.LangmuirAdsorptionInterface.cross_readout_consistency`,
  `LeanPool.LangmuirAdsorptionInterface.width_identification`,
  `LeanPool.LangmuirAdsorptionInterface.monotonicity_exact`,
  `LeanPool.LangmuirAdsorptionInterface.interval_readout_bounds`,
  `LeanPool.LangmuirAdsorptionInterface.interval_width_bounds`,
  `LeanPool.LangmuirAdsorptionInterface.interval_common_width`,
  `LeanPool.LangmuirAdsorptionInterface.interval_common_width_iff`,
  `LeanPool.LangmuirAdsorptionInterface.calibrated_load_width_recovery`,
  `LeanPool.LangmuirAdsorptionInterface.calibrated_load_width_band_iff`,
  `LeanPool.LangmuirAdsorptionInterface.calibrated_width_band_iff`,
  `LeanPool.LangmuirAdsorptionInterface.displacement_evolution`,
  `LeanPool.LangmuirAdsorptionInterface.crossing_evolution`,
  `LeanPool.LangmuirAdsorptionInterface.accumulation_exact`,
  `LeanPool.LangmuirAdsorptionInterface.tolerance_attainment`,
  `LeanPool.LangmuirAdsorptionInterface.finite_arrival_obstruction`,
  `LeanPool.LangmuirAdsorptionInterface.driven_attainment`,
  `LeanPool.LangmuirAdsorptionInterface.width_regimes`,
  `LeanPool.LangmuirAdsorptionInterface.scaling_regimes`,
  `LeanPool.LangmuirAdsorptionInterface.degeneracy_obstruction`,
  `LeanPool.LangmuirAdsorptionInterface.falsification_kill_criteria`,
  `LeanPool.LangmuirAdsorptionInterface.capstone_langmuir_adsorption_interface`
Tags: mathematical-physics, interface, falsification
MSC: 82B20, 82C20
-/

/-!
# LangmuirAdsorptionInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known competitive
Langmuir relation and the specified dynamics.

Known relation: two species with dimensionless loads
a and b, affinity times pressure each, cover
a / (1 + a + b) and b / (1 + a + b) of a surface
with empty share 1 / (1 + a + b). Haseeb et al.
give the normalized competitive law in equations 5 and 7
of [their paper](https://doi.org/10.1021/acs.analchem.4c04663).
The candidate model multiplies both affinities by
H / (H + sigma), so total coverage falls below
sharp and empty share rises at positive width. With positive scale and loads,
the selectivity ratio is `a / b` at every positive width. Half coverage occurs
at `sigma = H * (a + b - 1)`. The width is positive for `a + b > 1`, with
`a + b = 1` giving the zero-width boundary. Raising one load displaces the
other species. For fixed positive scale and loads, two empty-share bands
with endpoints below one admit exactly the nonnegative widths in their
inverse-interval intersection. The earlier positive-width bounds came from
the original formalization. The [Lean Pool review-response extension][joint-width]
adds the exact nonnegative-width criterion. Positive width is unique for an
empty target above its sharp share and below one, or for a positive
total or species-one target below its sharp share.
At a known positive scale with positive loads, two empty shares before and
after a known positive increment to the first load determine the nonnegative
width and the original total load. For ordered readout bands with positive
endpoints and baseline upper endpoint below one, the shifted odds bands
give exactly the feasible attenuated total loads at each nonnegative width.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.

[joint-width]: https://github.com/malahydeal/lean-pool/blob/df73f28edad6bc8f5e372858e202b538dfff2bde/LeanPool/LangmuirAdsorptionInterface/Interval.lean#L224-L285
-/
