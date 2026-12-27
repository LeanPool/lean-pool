/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PlanetYWarpEvolution.Attainment
public import LeanPool.PlanetYWarpEvolution.Basic
public import LeanPool.PlanetYWarpEvolution.Classifier
public import LeanPool.PlanetYWarpEvolution.Evolution
public import LeanPool.PlanetYWarpEvolution.Falsification

/-!
# Planet Y warp evolution: specified tilt dynamics, classifier filtering, and attainment of evidence and discovery bars

Source: doi:10.5281/zenodo.25661461, url:https://github.com/malahydeal/lean-pool/tree/malahydeal/planet-y-warp-evolution
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.PlanetYWarpEvolution.evolve_closed_form`,
  `LeanPool.PlanetYWarpEvolution.distance_to_forced_scales`,
  `LeanPool.PlanetYWarpEvolution.forced_plane_exact_solution`,
  `LeanPool.PlanetYWarpEvolution.step_invertible`,
  `LeanPool.PlanetYWarpEvolution.contraction_strict_decrease`,
  `LeanPool.PlanetYWarpEvolution.finite_time_attainment_iff`,
  `LeanPool.PlanetYWarpEvolution.driven_attainment_constructions`,
  `LeanPool.PlanetYWarpEvolution.attainment_nonunique`,
  `LeanPool.PlanetYWarpEvolution.evidence_attainment_iff`,
  `LeanPool.PlanetYWarpEvolution.discovery_attainment_iff`,
  `LeanPool.PlanetYWarpEvolution.declared_doubling_attainment`,
  `LeanPool.PlanetYWarpEvolution.classifier_filter_closed_form`,
  `LeanPool.PlanetYWarpEvolution.classifier_no_reattainment`,
  `LeanPool.PlanetYWarpEvolution.falsification_evolution_criteria`,
  `LeanPool.PlanetYWarpEvolution.capstone_planet_y_warp_evolution`
Tags: mathematical-physics, planetary-science, discrete-dynamics, attainment
MSC: 85A04, 62F03
-/

/-!
## Overview

Candidate only. No discovery claim. The warp is not
robust. Claims only what Lean proves. This entry
module publicly imports the result modules.

The specified model is a discrete evolution of a
declared warp state over `Rat`: a tilt vector in a
rational chart, a significance accumulator in
`deltaLogL` units under the declared convention
`sigma^2 = 2 * deltaLogL`, and a sample count. One
step precesses and contracts the tilt deviation from
a declared forced plane, gains one declared batch of
`deltaLogL`, and grows the sample by one batch.
Classifier tightening is a second specified
evolution: a significance reading scaled by a
declared retention factor, iterated.

Headline content: the evolution has an exact closed
form; squared distance to the forced plane scales by
`(retention^2)^t` under unit precession; the forced
plane is an exact solution; the step is invertible
with an explicit inverse; strict retention contracts
strictly without finite-time arrival; finite-time
attainment of the forced plane holds if and only if
the state started there or retention is zero with a
step run; any target tilt, and either significance
bar exactly, is attained by explicit constructions;
attainment is not unique; evidence and discovery
attainment are exact covering if-and-only-ifs, with
discovery implying evidence and the bars `8` apart
in `deltaLogL` units; on the declared record one
doubling batch attains evidence and not discovery,
three attain discovery, conditional on the declared
gain; classifier filtering has closed form
`c^t * sigma` and a below-floor reading never
re-attains the floor, which covers every declared
independent tier; revival and kill criteria are
disjoint, the declared record meets neither, and
wrong-direction states never revive.

## Fences

Retention, precession, forced plane, batch gain,
batch size, and filter retention are declared model
inputs, not derived constants and not observations.
No perturber, warp, significance, or planet is
derived from the dynamics. Declared readings are the
2026-12-26 reproduction and stress-test record
(reproduction `2.714` sigma, `deltaLogL = 3.68`,
`n = 46`; independent tiers `1.978`, `1.608`,
`1.156`, `0.63`, `0.329` sigma, all below the `2`
sigma floor), from an SBDynT-like classifier that is
not official SBDynT, mismatch both ways; nothing
here refutes Siraj, Chyba and Tremaine (2025),
arXiv:2508.14156, doi:10.1093/mnrasl/slaf091, cited
for declared inputs only. Official SBDynT on the
current catalog plus Rubin growth is the decisive
replication. No exclusion from non-detection is
claimed. No naming right, priority, or discovery is
asserted.

Background: Joe Bolle, Planet Y stress-test record,
Zenodo DOI 10.5281/zenodo.25661461 (Apache-2.0), and
main paper, Zenodo DOI 10.5281/zenodo.24525538
(CC BY 4.0 background record, distinct from this
Apache-2.0 Lean source by Joe Bolle and Kai). The
wider programme's C19 lattice foundation is Greg D.
Partin's construction (c19-core, MIT-licensed),
credited distinctly; Partin is not a coauthor here,
no C19 result is used, and no derivation of this
dynamics from C19 is claimed.

Overlap fence. PlanetYWarp proves the static record:
reproduction enclosures, significance fences,
classifier non-robustness of the declared tiers,
degradation index, hiding states. This project
re-proves none of its mains. Its object is the
iterated evolution itself and finite-time attainment
under it: closed-form dynamics, contraction without
arrival, explicit attaining constructions, covering
criteria for the bars, and filter no-reattainment.
Different object (evolved states, not static
readings), different mechanism (precession plus
retention, batch accumulation, multiplicative
filtering), different kill criteria (wrong-direction
persistence, killed-accumulator persistence,
below-floor no-reattainment).
-/
