/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PulseEvolution.Attainment
public import LeanPool.PulseEvolution.Basic
public import LeanPool.PulseEvolution.Energy
public import LeanPool.PulseEvolution.Evolution
public import LeanPool.PulseEvolution.Falsification

/-!
# Pulse evolution on a discrete harmonic chain: iterated symplectic evolution, recoil attainment, finite propagation, and modified-energy invariance

Source: doi:10.5281/zenodo.24525538, url:https://github.com/malahydeal/lean-pool/tree/malahydeal/pulse-evolution
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.PulseEvolution.momentum_evolve_preserved`,
  `LeanPool.PulseEvolution.rigid_exact_evolution`,
  `LeanPool.PulseEvolution.finite_propagation_impulse`,
  `LeanPool.PulseEvolution.step_invertible`,
  `LeanPool.PulseEvolution.affine_prestress_end_forces`,
  `LeanPool.PulseEvolution.impulse_recoil_attainment`,
  `LeanPool.PulseEvolution.attainment_nonunique`,
  `LeanPool.PulseEvolution.recoil_attainment_iff`,
  `LeanPool.PulseEvolution.driven_recoil_attainment`,
  `LeanPool.PulseEvolution.impulse_energy_excess`,
  `LeanPool.PulseEvolution.energy_change_exact`,
  `LeanPool.PulseEvolution.modified_energy_evolve_invariant`,
  `LeanPool.PulseEvolution.energy_floor_iff_rigid`,
  `LeanPool.PulseEvolution.recoil_threshold_iff`,
  `LeanPool.PulseEvolution.capstone_pulse_evolution`
Tags: mathematical-physics, discrete-dynamics, symplectic-integration, attainment
MSC: 70F99, 65P10
-/

/-!
## Overview

Candidate model only. Claims only what Lean proves.
This entry module publicly imports the result modules.

The specified model is a finite one-dimensional
discrete harmonic chain over `Rat`: `sites` sites of
uniform declared mass, nearest-neighbour springs of
declared stiffness, free ends (absent end bonds), and
one explicit symplectic kick-drift step of declared
length `dt`, iterated. The subject is the evolution
itself and what evolved states attain, not algebraic
identities on arbitrary states.

Headline content: total momentum is preserved through
any number of steps; rigid translation is an exact
solution with explicit displacement formula; an impulse
deposited at one site with velocity `-pulse / mass`
evolves with centre-of-mass velocity exactly the
recoil velocity `-pulse / M` at every step, as does
rigid translation at that velocity, and the two
attaining histories are genuinely different; attainment
holds if and only if the initial momentum is `-pulse`;
a constant driven-end force given by an explicit
formula attains the recoil after any prescribed
positive number of steps; disturbances propagate at
most one site per step; the step is invertible with an
explicit inverse; affine prestress has interior force
zero and end forces `±stiffness * d`; the mechanical
energy has an exact one-step change formula and the
modified energy is conserved exactly through the whole
evolution; the energy floor `P^2 / (2 * M)` is attained
exactly by rigid states; and recoil-speed thresholds
for evolved states are sharp if-and-only-if statements.

## Fences

The chain, site mass, stiffness, step length, and pulse
momentum are declared model inputs, not derived
constants of nature. No continuum limit, dispersion
relation, mode spectrum, reflection coefficient, or
physical observation is claimed. The symplectic step is
the dynamics; its mechanical energy is not claimed
conserved, only the modified energy, exactly as proved.

Background: Joe Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538 (CC BY 4.0 background record,
distinct from this Apache-2.0 Lean source by Joe Bolle
and Kai). The C19 lattice foundation is Greg D.
Partin's construction (c19-core, MIT-licensed),
credited distinctly; Partin is not a coauthor here, no
C19 result is used, and no derivation of this chain or
of recoil from C19 dynamics is claimed.

Overlap fence. BounceInterface proves a sharp-interface
reflection law; ColdFrontMeasured proves measurement
theory for that law; StringModes proves normal-mode
facts for a string; PulseRecoil proves segment momentum
bookkeeping and recoil formulas without displacement
evolution or attainment. This project re-proves none of
their mains. Its object is the iterated state evolution
of the chain and the recoil attainment of evolved
states, with finite propagation, invertibility, and
modified-energy invariance as the mechanisms.
-/
