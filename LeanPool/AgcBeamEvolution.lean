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

/-!
# AGC beam evolution: iterated dilution and injection dynamics, attainment, driven construction, and sharp falsification thresholds for a dark-galaxy candidate

Source: doi:10.5281/zenodo.24525538, url:https://github.com/malahydeal/lean-pool/tree/malahydeal/agc-beam-evolution
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.AgcBeamEvolution.evolve_closed_form`,
  `LeanPool.AgcBeamEvolution.cross_invariant_evolve`,
  `LeanPool.AgcBeamEvolution.dilution_step_difference`,
  `LeanPool.AgcBeamEvolution.dilution_evolve_monotone`,
  `LeanPool.AgcBeamEvolution.step_invertible`,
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
## Overview

Candidate only, not a confirmed dark galaxy. Claims
only what Lean proves. This entry module publicly
imports the result modules.

The specified model is an affine evolution over `Rat`
for the beam-dilution and injection observables of
AGC 322753, the dark-galaxy candidate of Monaci,
Forbes, Couch, and Brodie (MNRAS 552(4), stag1874,
2026, DOI 10.1093/mnras/stag1874): a state carries
source area, beam area, and injected flux, and one
step adds three declared increments, iterated. The
subject is the evolution itself and what evolved
states attain, not static identities on arbitrary
states.

Headline content: the evolved state has an exact
closed form; the cross drift
`srcStep * beam - beamStep * src` is invariant through
every step and its sign fixes dilution direction for
the whole history, with the exact one-step dilution
difference given by the invariant over the product of
successive total areas; the step is invertible with
an explicit inverse; evolved dilution attains a
declared target exactly on one explicit linear
equation, half dilution exactly at equal evolved
areas, and an exhibited source increment drives
attainment of any target other than `1` after any
prescribed positive number of steps, uniquely;
attainment is not unique, since the doubled history
attains the same dilution at every step from a
different state; an exhibited flux increment attains
any prescribed flux or injection margin; the margin
evolves affinely with recovery exactly on a linear
inequality in step count; the evolved
signal-to-noise-squared recovery threshold `25` is a
sharp squared-flux inequality; dilution thresholds
for evolved states are sharp if-and-only-if
statements; and the endpoint attainments `0` and `1`
never occur at positive areas. A concrete witness on
the declared beams attains half dilution in one
declared beam-shrink step from the Arecibo area proxy
to the FAST area proxy.

## Fences

The increments are declared scenario inputs, not
measured rates; no area or flux is claimed to evolve
by them in nature. Every observational number is a
declared input cited to Monaci et al. 2026 or to the
2026-12-26 archival reanalysis grid. The authors call
AGC 322753 a candidate, note it is too massive to be
totally starless in current models, and do not exclude
a tidal origin in principle. No counterpart, absence,
dark or tidal classification, survey limit, or
observation is proved. Dilution is a declared model,
not a beam pattern; areas are proxies and only ratios
are used; magnitudes and square roots are never
evaluated.

Background: Joe Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538 (CC BY 4.0 background record,
distinct from this Apache-2.0 Lean source by Joe
Bolle and Kai). The C19 lattice foundation is Greg D.
Partin's construction (c19-core, MIT-licensed),
credited distinctly; Partin is not a coauthor here,
no C19 result is used, and no derivation of this
dynamics from C19 is claimed.

Overlap fence. AgcDarkGalaxy proves static
identifiability for the same candidate: surface
brightness scaling, threshold masses, completeness
bounds, and beam dilution bounds on arbitrary states,
with no specified dynamics, no iterated state, and no
attainment theorem; that gap is exactly what this
project fills. PulseEvolution proves evolution and
attainment for a discrete harmonic chain, a different
object with different observables and kill criteria.
This project re-proves none of their mains. Its
object is the iterated affine evolution of source
area, beam area, and injected flux, with the cross
drift invariant, driven attainment constructions, and
sharp evolved thresholds as the mechanisms.
-/
