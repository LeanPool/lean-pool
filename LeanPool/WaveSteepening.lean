/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# WaveSteepening

Original Lean formalization by Joe Bolle with Kai,
released under Apache-2.0 as in the file headers.
Candidate model only. Claims only what Lean proves.

A specified discrete Burgers / nonlinear transport
model over rational sites. The conservative site update
moves each site by `-lam` times the Burgers flux
difference across it, so segment totals telescope to
boundary flux only. The characteristic gradient update
is the exact Riccati flow step `w / (1 + dt * w)`, whose
reciprocal advances linearly, proved by induction:
compression `w < 0` amplifies past every multiple of
its initial gradient and shocks at the exact time
`-1 / w`, sharply enclosed by slope bounds, with
unbounded steepening on approach, characteristic
crossing and order reversal, no single-valued smooth
continuation past crossing, and entropy selection of
compression jumps. Rarefaction `w > 0` is the exact
opposite sign regime: decay, sign preserved, formal
shock time in the past. The Euler slope step a uniform
triple of sites undergoes is compared with the exact
step, including its sign-flip fence. Falsification
criteria and anti-fitting fences are theorems.

Overlap fence. LatticeTransport proves linear lattice
transport; BounceInterface proves the sharp-interface
reflection law, stacks, and lattice flux. Neither
proves nonlinear gradient amplification, shock
formation time, entropy selection, or rarefaction
decay, and this project re-proves none of their mains:
no reflection coefficient, impedance ratio, or linear
transport readout appears here. Its subject is
nonlinear steepening and shock time.

Background: Joseph Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 Lean source. The C19 lattice foundation is
Greg D. Partin's construction (c19-core), credited
distinctly; Partin is not a coauthor, and no derivation
of this transport model from C19 dynamics is claimed.
No continuum PDE existence, viscosity limit, or
measured wave is claimed; the Rat value at the shock
time is a convention, fenced as one.

Entry point: `LeanPool.WaveSteepening.Imports`.
-/
