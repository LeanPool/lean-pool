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
Title: Langmuir adsorption interface: width-softened competitive coverage
Source: https://github.com/malahydeal/lean-pool
Authors: Joe Bolle, Kai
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
with empty share 1 / (1 + a + b); the adsorption
record is cited qualitatively only with no measured
value used and no DOI asserted. Candidate: interface
width sigma against scale H softens both affinities
by H / (H + sigma), so total coverage falls below
sharp and empty share rises, while the selectivity
ratio stays exactly a / b at every width. Half
coverage holds exactly at sigma = H (a + b - 1).
Raising one load displaces the other species.
Interval readouts force sharp bounds, targets are
attained uniquely, exact sharp arrival is
obstructed, and exact kill criteria are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
