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
public import LeanPool.SectorPhaseEvolution.PreparedBridge
public import LeanPool.SectorPhaseEvolution.Stability

/-!
# Sector phase evolution: finite-family attainment beyond PreparedStability two-sector relaxation, driven critical-mean attainment, and variance non-growth band

Source: original Apache-2.0 Lean formalization by Joe Bolle
with Kai, https://github.com/malahydeal/lean-pool/tree/malahydeal/sector-phase-evolution
Background paper (distinct CC BY 4.0 record, not the code
license): doi:10.5281/zenodo.24525538
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.SectorPhaseEvolution.two_sector_evolve_eq_prepared_relaxIter`,
  `LeanPool.SectorPhaseEvolution.uniform_attainment_iff`,
  `LeanPool.SectorPhaseEvolution.prepared_attainment_iff`,
  `LeanPool.SectorPhaseEvolution.one_step_attainment_characterised`,
  `LeanPool.SectorPhaseEvolution.driven_prepared_attainment`,
  `LeanPool.SectorPhaseEvolution.driven_prepared_iff`,
  `LeanPool.SectorPhaseEvolution.variance_evolve_le_of_band`,
  `LeanPool.SectorPhaseEvolution.stability_band_iff`,
  `LeanPool.SectorPhaseEvolution.phase_sign_and_overshoot`,
  `LeanPool.SectorPhaseEvolution.falsification_no_go`
Tags: mathematical-physics, discrete-dynamics, attainment, stability
MSC: 70F99, 37N99
-/

/-!
## Overview

Candidate model only. Claims only what Lean proves.
This entry module publicly imports the result modules.

Consolidated with PreparedStability (PR #1590), which
already defines the two-sector mean-coupling update
(`relaxStep` / `relaxIter`) and proves mean preservation,
deviation scaling by `(1 - coupling)^n`, non-growth in
the band, unit equalization, and fixed uniform states.
`PreparedBridge` proves this project's two-sector
evolution is exactly that `relaxIter`; those claims are
reused by reference, not re-proved or re-advertised.
The explicit evolved-density formula is the standard
averaging projection (mean fixed, zero-mean component
scaled) and is auxiliary here, not a main.

The mains are what the finite family adds: uniform and
prepared attainment characterisations at an arbitrary
declared sector count, unique one-step preparation
coupling, driven attainment with the critical-mean
conclusion (any coupling) distinguished from the
uniformly prepared conclusion (unit coupling only),
finite-family variance non-growth in `[0, 2]` with
sharpness necessity stated at two sectors, phase-sign
regimes assuming initial mean equals critical density
(overshoot/amplification one step from above critical),
and the falsification no-go bundle.

## Fences

Sector count, coupling, and critical density are
declared model inputs, not derived constants. No
continuum limit, dispersion, mode spectrum, or physical
observation is claimed. Variance is the unnormalized
sum of squared deviations. The band is variance
non-growth for the stated dynamics, nothing stronger.

Background: Joe Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538 (CC BY 4.0, distinct from this
Apache-2.0 Lean source by Joe Bolle and Kai). Greg D.
Partin's C19/c19-core is MIT-licensed, credited
distinctly; Partin is not a coauthor, no C19 result is
used, and no derivation from C19 is claimed.
-/
