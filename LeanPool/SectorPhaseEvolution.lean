/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SectorPhaseEvolution.Attainment
public import LeanPool.SectorPhaseEvolution.Basic
public import LeanPool.SectorPhaseEvolution.Evolution
public import LeanPool.SectorPhaseEvolution.PreparedBridge
public import LeanPool.SectorPhaseEvolution.Falsification
public import LeanPool.SectorPhaseEvolution.PairExchange
public import LeanPool.SectorPhaseEvolution.Stability

/-!
# Finite-sector mean coupling, critical attainment, and the sharp variance band

Source: url:https://github.com/malahydeal/lean-pool/tree/e6c369ec20a1735ee9fb2e2dc121eda9293fa312/LeanPool/SectorPhaseEvolution
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.SectorPhaseEvolution.mean_evolve_preserved`,
  `LeanPool.SectorPhaseEvolution.explicit_sector_evolution`,
  `LeanPool.SectorPhaseEvolution.variance_evolve_exact`,
  `LeanPool.SectorPhaseEvolution.uniform_attainment_iff`,
  `LeanPool.SectorPhaseEvolution.prepared_attainment_iff`,
  `LeanPool.SectorPhaseEvolution.one_step_attainment_characterised`,
  `LeanPool.SectorPhaseEvolution.driven_prepared_attainment`,
  `LeanPool.SectorPhaseEvolution.attainment_nonunique`,
  `LeanPool.SectorPhaseEvolution.prepared_state_stable`,
  `LeanPool.SectorPhaseEvolution.stability_band_iff`,
  `LeanPool.SectorPhaseEvolution.strict_contraction_interior`,
  `LeanPool.SectorPhaseEvolution.phase_sign_and_overshoot`,
  `LeanPool.SectorPhaseEvolution.split_sector_witness`,
  `LeanPool.SectorPhaseEvolution.falsification_no_go`,
  `LeanPool.SectorPhaseEvolution.capstone_sector_phase_evolution`,
  `LeanPool.SectorPhaseEvolution.two_sector_evolve_eq_prepared_relaxIter`,
  `LeanPool.SectorPhaseEvolution.variance_split_of_two_le`,
  `LeanPool.SectorPhaseEvolution.critical_mean_variance_band_iff`,
  `LeanPool.SectorPhaseEvolution.variance_band_all_counts`,
  `LeanPool.SectorPhaseEvolution.driven_prepared_iff`,
  `LeanPool.SectorPhaseEvolution.variance_evolve_le_of_band`,
  `LeanPool.SectorPhaseEvolution.variance_pairExchangeStep`,
  `LeanPool.SectorPhaseEvolution.pairExchange_variance_band_iff`
Tags: mathematical-physics, discrete-dynamics, attainment, stability
MSC: 70F99, 37N99
-/

/-!
## Finite-sector model

The two-sector case uses the shared PreparedStability relaxation.
The finite-family results give the sharp variance band, including
its necessity at critical mean and the degenerate counts. The separate
local exchange yields an independent contrast mode and a sharp joint
stability region for the two coupling parameters.
-/
