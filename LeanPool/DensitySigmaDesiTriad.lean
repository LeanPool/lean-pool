/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaDesiTriad.Attainment
public import LeanPool.DensitySigmaDesiTriad.Basic
public import LeanPool.DensitySigmaDesiTriad.Evolution
public import LeanPool.DensitySigmaDesiTriad.Falsification
public import LeanPool.DensitySigmaDesiTriad.Regimes

/-!
# Density sigma DESI triad: three channels evolve to one width

Source: url:https://github.com/malahydeal/lean-pool/tree/2ba5f8043c468186f2a510a0bbbaa133176c528c/LeanPool/DensitySigmaDesiTriad
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.DensitySigmaDesiTriad.channel_readouts_and_inversion`,
  `LeanPool.DensitySigmaDesiTriad.beat_timing_readout`,
  `LeanPool.DensitySigmaDesiTriad.coupled_step_mutual_effect`,
  `LeanPool.DensitySigmaDesiTriad.mean_invariant_deviation_evolution`,
  `LeanPool.DensitySigmaDesiTriad.closed_form_evolution`,
  `LeanPool.DensitySigmaDesiTriad.variance_dissipation`,
  `LeanPool.DensitySigmaDesiTriad.consensus_attainment`,
  `LeanPool.DensitySigmaDesiTriad.finite_arrival_characterization`,
  `LeanPool.DensitySigmaDesiTriad.driven_attainment`,
  `LeanPool.DensitySigmaDesiTriad.critical_and_unstable_regimes`,
  `LeanPool.DensitySigmaDesiTriad.dropout_channel_bias`,
  `LeanPool.DensitySigmaDesiTriad.cross_channel_prediction`,
  `LeanPool.DensitySigmaDesiTriad.drop_one_obstruction`,
  `LeanPool.DensitySigmaDesiTriad.falsification_kill_criteria`,
  `LeanPool.DensitySigmaDesiTriad.capstone_density_sigma_desi_triad`,
  `LeanPool.DensitySigmaDesiTriad.nonnegative_evolution_iff`,
  `LeanPool.DensitySigmaDesiTriad.dropout_target_offset`,
  `LeanPool.DensitySigmaDesiTriad.dropout_target_attainment`,
  `LeanPool.DensitySigmaDesiTriad.dropout_observation_gap`,
  `LeanPool.DensitySigmaDesiTriad.dropout_rejoin_recovers_beat`
Tags: mathematical-physics, interface, feedback, falsification
MSC: 85A05, 37N10
-/
/-!
## Model scope

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known channel
relations and the specified dynamics.

Density is the sector, sigma is the width, the DESI
beat is the timing readout. Three channels each
estimate the same dimensionless width ratio and are
coupled: each estimate is pulled toward the other
two by a declared gain. For signed estimates, gains
strictly between zero and two thirds give convergence
to consensus. Sigma is consensus times a declared scale. Exact
invariant, deviation factor `1 - 3 * g`, closed
forms, variance dissipation, tolerance attainment,
finite-arrival characterization, driven attainment,
critical and unstable regimes, a sharp invariant nonnegative domain,
the active-pair target during dropout, recovery of the frozen estimate
from readouts across rejoining,
cross-channel prediction at consensus, drop-one
obstruction, and falsification kill criteria.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. DESI credited for
beat timing context only; no DESI data value used.
Physical realization remains open.
-/
