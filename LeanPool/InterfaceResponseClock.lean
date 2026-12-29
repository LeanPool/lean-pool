/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.InterfaceResponseClock.Falsification
public import LeanPool.InterfaceResponseClock.Bridge
public import LeanPool.InterfaceResponseClock.ClosedBridge
public import LeanPool.InterfaceResponseClock.Submission

/-!
# InterfaceResponseClock

Exact rational formalization of a declared first-order Laplace
interface response `H = 1 / (1 + i * w * tau)`, read by phase.
The sweet spot `w * tau = 1` is unique and maximally sensitive,
readouts determine the probe coordinate and clock uniquely,
two frequencies obey one falsifiable consistency relation,
branch phase equality forces equal branch clocks (ratio one),
width and carrier are constructively non-identifiable from the
response alone, and the light carrier is a conditional
equivalence to test with independent width and clock, never an
assumption. Candidate model only: no derivation of `tau`,
width, or carrier, no measured bounce or phase, and no claim
that nature realizes the declared response. Bridge module: three-channel merger with merged
GravityHesitanceAtmosphere (mass ratio sigma/H, magnitude load
k*sigma) and C19ObliqueBounce (sharp witness -1/17): mass,
magnitude, and phase over-determine (sigma, c, tau), light
carrier forces phase coordinate = magnitude load, kernels
cannot both be exact at positive load. Distinct from
`LocalClockInterface` (gravitational clock rate). Greg D.
Partin's C19 spinor and helicity sector is credited distinctly,
not a coauthor; no C19 result is used. Provenance: Joseph Bolle
directed the research, designed and selected the model, and
reviewed the result; Kai, an AI, wrote most of the Lean proofs
and handled the formalization and port. Joseph Bolle is
responsible for the submission.
-/
