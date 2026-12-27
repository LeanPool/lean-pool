/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaBeat.Attainment
public import LeanPool.DensitySigmaBeat.Basic
public import LeanPool.DensitySigmaBeat.BeatTiming
public import LeanPool.DensitySigmaBeat.Evolution
public import LeanPool.DensitySigmaBeat.Falsification

/-!
# DensitySigmaBeat

Original Lean formalization by Joe Bolle with Kai, Apache-2.0.
Mixed provenance: Joe Bolle directed the research, designed and
selected the model, and reviewed the statements and fences; Kai
(AI) produced the formalization and port. Candidate model only.
Claims only what Lean proves, exactly under the stated hypotheses.

Two density sectors carry quadrature density-contrast phasors
over `Rat`. Each sector has a declared width, `sigmaA` and
`sigmaB`, and one step has declared duration `dt`; in one step
a sector phasor rotates by the exact rational unit turn whose
half-angle tangent is `dt / (2 * sigma)`, so a narrower sector
turns faster. The relative phasor `b * conj a` rotates by the
beat turn `(turnB - turnA) / (1 + turnA * turnB)` at every
step, with closed form
`2 * dt * (sigmaA - sigmaB) / (4 * sigmaA * sigmaB + dt * dt)`.
Sector, relative, and total powers are preserved exactly; the
step is invertible; equal widths give no beat; the beat sign
and thresholds are sharp if-and-only-if statements in the
widths; an explicit width attains a prescribed beat turn;
alignment and anti-phase are attained by explicit initial
states at any prescribed step, non-uniquely, characterized
exactly by the initial relative phasor, and by an explicit
impulse; quarter-turn beat timing is exact; and interference
power lies on its exact envelope. Sigma is a declared input,
not derived.

Reuse fence: Greg D. Partin's C19Core (MIT, pinned in
formalization.yaml) is referenced, not imported. Its nearest
beat-adjacent interface, `twoChi_vector_force`, is a lattice
vector-force identity for a prescribed carrier and its squared
harmonic; it does not state this width-driven rational
relative-phasor beat, threshold, or attainment, and pool
projects are independent. No C19 theorem is restated or used.
DensityGradient has no two-sector quadrature
state or beat timing; SigmaGeometry leaves sigma conditional
and has no iterated evolution; SectorReadout is readout and
inversion, not attainment at a prescribed step;
PulseEvolution and CoupledWaveReflection evolve chains, not
width-driven density sectors. None of their mains is
re-proved. Background: Joe Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 source. C19 foundation is Greg D. Partin's
construction (c19-core, MIT-licensed), credited distinctly as
background only; Partin is not a coauthor, no C19 code is
imported or copied, and no C19 result is used. Physical
realization remains open.
-/
