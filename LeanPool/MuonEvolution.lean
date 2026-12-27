/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonEvolution.Attainment
public import LeanPool.MuonEvolution.Basic
public import LeanPool.MuonEvolution.Evolution
public import LeanPool.MuonEvolution.Falsification
public import LeanPool.MuonEvolution.Residual

/-!
# Muon kappa evolution: specified relaxation dynamics, residual attainment, and falsification of readout histories

Source: doi:10.5281/zenodo.24525372, url:https://github.com/malahydeal/lean-pool/tree/malahydeal/muon-evolution
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.MuonEvolution.evolve_closed_form`,
  `LeanPool.MuonEvolution.fixed_point_evolution`,
  `LeanPool.MuonEvolution.evolve_add`,
  `LeanPool.MuonEvolution.history_difference`,
  `LeanPool.MuonEvolution.contraction_bound`,
  `LeanPool.MuonEvolution.residual_attainment_iff`,
  `LeanPool.MuonEvolution.residual_attainment_construction`,
  `LeanPool.MuonEvolution.driven_residual_attainment`,
  `LeanPool.MuonEvolution.attainment_nonunique`,
  `LeanPool.MuonEvolution.kappa_one_evolution_overshoot`,
  `LeanPool.MuonEvolution.residual_gap_evolution_disjoint`,
  `LeanPool.MuonEvolution.residual_band_iff`,
  `LeanPool.MuonEvolution.readout_threshold_iff`,
  `LeanPool.MuonEvolution.jump_falsification`,
  `LeanPool.MuonEvolution.capstone_muon_evolution`
Tags: mathematical-physics, discrete-dynamics, attainment, falsification
MSC: 70F99, 81V99
-/

/-!
## Overview

Candidate model only. Claims only what Lean proves.
This entry module publicly imports the result modules.

The specified dynamics is affine relaxation of the muon
density coupling `kappa` toward a declared target, over
exact rationals: one step keeps the fraction `q` of the
deviation from target, iterated as `evolve p kappa t`,
with readout `shiftAt p kappa t = evolve * 6931 * eps`
in units of `10^-11`. The subject is evolution and
attainment, not the static readout.

Headline content: the closed form
`target + q ^ t * (kappa - target)`; the target as
unique fixed point away from frozen retention;
composition of histories; two histories forgetting their
difference at exactly rate `q ^ t`; contraction of
deviation with equality before inequality; residual
attainment at step `t` characterised exactly, attained
by an exhibited initial coupling, and also attained by
an exhibited constant driven deposit from a different
initial coupling, so one readout cannot identify the
mechanism; the `kappa = 1` history overshooting the
residual `38` at every step from the declared amplitude
box; residual and method-gap attainments forcing
disjoint evolved-coupling intervals; the residual band
as an exact if-and-only-if; sharp readout thresholds;
and the one-step jump equalling exactly the fraction
`1 - q` of the remaining distance to the target readout,
directed toward it and never crossing it.

## Fences

`kappa` is underived. Retention `q`, target, and
amplitude `eps` are declared inputs, not derived
constants, and no theorem derives any of them or claims
nature relaxes this way. Attaining values name what
attainment would require given the declared inputs.
Thresholds are exact within the specified dynamics; a
measured violation kills the dynamics or a declared
input, with no fitted parameter to adjust.

Background: Joe Bolle, muon `g-2` paper, Zenodo DOI
10.5281/zenodo.24525372 (CC BY 4.0), and main paper,
Zenodo DOI 10.5281/zenodo.24525538 (CC BY 4.0); both are
background records, distinct from this Apache-2.0 Lean
source by Joe Bolle and Kai. The C19 lattice foundation
is Greg D. Partin's construction (c19-core,
MIT-licensed), credited distinctly; Partin is not a
coauthor, no C19 result is used, and no derivation of
`kappa`, retention, or this relaxation from C19 dynamics
is claimed.

Overlap fence. MuonAnomaly proves the static readout
analysis for a frozen coupling: forced interval,
overshoot, gap disjointness, thresholds. It has no
state, step, or history. MuonProtocol proves measurement
protocol facts. This project re-proves none of their
mains; its object is the iterated evolution of the
coupling and what evolved states attain, with closed
form, history-difference decay, driven attainment,
transient attainment, and jump and two-time
falsification criteria as the mechanisms. Where a static
interval reappears, it is pinned on the evolved state at
a named step, which is the new content.
-/
