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
Authors: Joseph Bolle, Kai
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

The model advances three rational width estimates by a shared gain. Its mean is invariant,
signed displacements scale by 1 − 3g, and variance is the sum of squared displacements. Gains
0 ≤ g ≤ 1/2 preserve all nonnegative triads. The active pair keeps its own mean during dropout
and reveals no information about the frozen estimate. For 0 < g ≤ 1/2, positive load and
nonnegative initial estimates, the final density and sigma readouts and the first density
readout after rejoin recover the frozen estimate. At positive load and nonnegative inputs, the
density and sigma readouts invert on [0, 1), and the candidate reciprocal beat readout inverts
on (0, 1]. The DESI Collaboration provides survey context.

The original Apache-2.0 baseline was written by Joe Bolle with Kai. Vasily Ilin and Codex
contributed the Lean Pool results on nonnegative trajectories, dropout targets and
frozen-estimate recovery. The background paper is archived at DOI 10.5281/zenodo.24525538.
Greg D. Partin’s C19 construction supplies separate background context.
-/
