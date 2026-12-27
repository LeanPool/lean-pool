/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SectorPhaseEvolution.Attainment
public import LeanPool.SectorPhaseEvolution.Basic
public import LeanPool.SectorPhaseEvolution.Evolution
public import LeanPool.SectorPhaseEvolution.Falsification
public import LeanPool.SectorPhaseEvolution.Stability

/-!
# Sector phase evolution: iterated mean coupling, prepared-state attainment, sharp stability band, and falsification thresholds

Source: doi:10.5281/zenodo.24525538, url:https://github.com/malahydeal/lean-pool/tree/malahydeal/sector-phase-evolution
Authors: Joe Bolle, Kai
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
  `LeanPool.SectorPhaseEvolution.capstone_sector_phase_evolution`
Tags: mathematical-physics, discrete-dynamics, attainment, stability
MSC: 70F99, 37N99
-/

/-!
## Overview

Candidate model only. Claims only what Lean proves.
This entry module publicly imports the result modules.

The specified model is a finite family of sectors with
exact rational densities, a declared coupling, and a
declared critical density. One step moves every sector
the coupling fraction of its distance toward the common
sector mean; the step is iterated. The subject is the
evolution itself and what evolved states attain, not
algebraic identities on arbitrary states.

Headline content: the mean is preserved through any
number of steps; every evolved density is the initial
mean plus the initial deviation rescaled by the factor
`1 - coupling` raised to the step count; the sector
variance is rescaled by the square of that power,
exactly; uniform attainment and prepared critical
attainment are characterised by exact if-and-only-if
statements, with the initial mean as an absolute
obstruction; unit coupling is the unique one-step
preparation coupling; an explicitly exhibited constant
uniform drive repairs a wrong mean in any prescribed
positive number of steps; attainment is not unique;
the prepared state is stable exactly inside the sharp
coupling band `[0, 2]`, with strict contraction in its
interior and exact growth outside it on a split
witness; coupling in `[0, 1]` never crosses the
critical density, coupling above `1` overshoots, and
negative coupling amplifies; and the falsification
thresholds are sharp no-go statements with no fitted
parameter to adjust.

## Fences

The sector count, coupling, and critical density are
declared model inputs, not derived constants of nature.
No continuum limit, dispersion relation, mode spectrum,
reflection coefficient, or physical observation is
claimed. The mean-coupling step is the dynamics; exact
uniformity is not claimed to arrive gradually in finite
time except where the characterisation says it does.

Background: Joe Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538 (CC BY 4.0 background record,
distinct from this Apache-2.0 Lean source by Joe Bolle
and Kai). The C19 lattice foundation is Greg D.
Partin's construction (c19-core, MIT-licensed),
credited distinctly; Partin is not a coauthor here, no
C19 result is used, and no derivation of this sector
dynamics from C19 dynamics is claimed.

Overlap fence. SectorReadout proves readout
identifiability and heavy-sector coordinate transport;
PreparedStability proves potential, Hessian, and
phase-separation stability of a compensated model;
CriticalDensity proves feasibility geometry of the
compensation boundary; PulseEvolution proves recoil
attainment for a harmonic chain. This project re-proves
none of their mains. Its object is the iterated
mean-coupling evolution of sector densities and the
attainment and stability of the prepared uniform
critical state under that specified dynamics.
-/
