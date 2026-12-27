/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ColdFrontEvolution.Attainment
public import LeanPool.ColdFrontEvolution.Basic
public import LeanPool.ColdFrontEvolution.Evolution
public import LeanPool.ColdFrontEvolution.Interface
public import LeanPool.ColdFrontEvolution.Measured

/-!
# Cold-front evolution: specified two-medium dynamics, packet reflection attainment, measured A3667 and RXCJ0352 boxes, sign decisiveness, and sharp falsification

Source: doi:10.5281/zenodo.24525538, url:https://github.com/malahydeal/lean-pool/tree/malahydeal/cold-front-evolution
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.ColdFrontEvolution.interface_matching_unique`,
  `LeanPool.ColdFrontEvolution.evolve_outgoing`,
  `LeanPool.ColdFrontEvolution.no_early_signal`,
  `LeanPool.ColdFrontEvolution.invEvolve_evolve`,
  `LeanPool.ColdFrontEvolution.segmentEnergy_step`,
  `LeanPool.ColdFrontEvolution.packet_reflection_attainment`,
  `LeanPool.ColdFrontEvolution.packet_energy_split`,
  `LeanPool.ColdFrontEvolution.steady_stream_attainment`,
  `LeanPool.ColdFrontEvolution.target_reflection_attainment`,
  `LeanPool.ColdFrontEvolution.reflection_sign_attainment`,
  `LeanPool.ColdFrontEvolution.a3667_evolved_window`,
  `LeanPool.ColdFrontEvolution.rxcj_evolved_sign_open`,
  `LeanPool.ColdFrontEvolution.evolved_front_ordering`,
  `LeanPool.ColdFrontEvolution.falsification_thresholds_sharp`,
  `LeanPool.ColdFrontEvolution.capstone_cold_front_evolution`
Tags: mathematical-physics, scattering, discrete-dynamics, attainment, interval-arithmetic
MSC: 81Q05, 35P25
-/

/-!
## Overview

Candidate model only. Claims only what Lean proves.
Bounce is predicted, not measured. This entry module
publicly imports the result modules.

The specified model is a two-medium characteristic
system over `Rat`: light and dense sides each carry
incoming and outgoing amplitude fields on Nat-indexed
sites, site `0` adjacent to the front, impedance ratio
`z = c * q` from density contrast `c` and temperature
factor `q`. One step shifts bulk amplitudes one site in
their direction of travel and produces the outgoing
interface amplitudes, proved to be the unique pair
matching pressure and velocity across the front. The
subject is evolution and attainment: exact field
formulas for every evolved state, no outgoing signal
before arrival, reversibility, exact segment energy
balance, a packet attaining exactly the reflected spike
`R * A` and transmitted spike `T * A` with exact energy
split, a steady stream fixed by the evolution, any
prescribed reflection target attained by an explicit
dense-side stream, and sign of the attained reflection
decided by `z` against `1`.

Measured layer: on the published-error rounded boxes,
A3667 (Vikhlinin et al. 2001, arXiv:astro-ph/0008496)
evolves sign-decisive positive with ratio in
`(362/1000, 566/1000)`; RXCJ0352.9+1941 (Sonkamble et
al. 2024, arXiv:2404.19549) sign is not determined, with
explicit evolved negative, zero, and positive witnesses;
every A3667 box point reflects above every RXCJ0352 box
point; falsification thresholds are sharp
if-and-only-if statements. Boxes are outward-rounded
supersets of the observational squared-ratio sets:
bounds and sign over the boxes cover the observational
subsets, exact corner attainment is for the rounded box
only. Printed centres and errors are exact decimals in
independent symmetric hard intervals; confidence levels
differ (RXCJ0352 spectral errors 90 percent) and no
covariance, posterior, or confidence conversion is
claimed.

## Fences

Contrast, temperature factor, equal wave speeds, and
the characteristic step are declared model inputs, not
derived constants. Whether a physical cold front
realizes this evolution remains open. No continuum
limit, dispersion, or observation is claimed.

Background: Joe Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538 (CC BY 4.0 background record,
distinct from this Apache-2.0 Lean source by Joe Bolle
and Kai). The C19 lattice foundation is Greg D.
Partin's construction (c19-core, MIT-licensed),
credited distinctly; Partin is not a coauthor here, no
C19 result is used, and no derivation of this evolution
from C19 dynamics is claimed.

Overlap fence. BounceInterface proves a sharp-interface
reflection law with stacks and cold-front boxes;
ColdFrontMeasured proves measurement theory for that
law (exact box images, precision, attenuation) with no
state evolution; CoupledWaveReflection proves generic
two-medium characteristic evolution at declared
impedances with no contrast-temperature factorization
and no measured boxes. This project re-proves none of
their mains. Its object is the cold-front evolution
itself: contrast-temperature parameterization, packet
and steady attainment, and the sign and falsification
of attained reflected packets over the two measured
boxes, with kill criteria stated on evolved states
(wrong-sign attained reflection, early outgoing signal,
segment energy jump unequal to boundary flux, A3667
ratio outside its window). Honest risk: a reviewer may
press overlap with CoupledWaveReflection's dynamics and
ColdFrontMeasured's boxes; the defence is the synthesis
headlines, where the measured sign and ordering are
theorems about explicit evolved packets, not about a
declared coefficient.
-/
