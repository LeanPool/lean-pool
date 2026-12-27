/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.HubbleInterfaceReadout.Attainment
public import LeanPool.HubbleInterfaceReadout.Basic
public import LeanPool.HubbleInterfaceReadout.Evolution
public import LeanPool.HubbleInterfaceReadout.Falsification
public import LeanPool.HubbleInterfaceReadout.Interval
public import LeanPool.HubbleInterfaceReadout.Observations
public import LeanPool.HubbleInterfaceReadout.Regimes

/-!
# Hubble interface readout: inverse-distance discrepancy and recovery of rate and offset

Source: url:https://github.com/malahydeal/lean-pool/tree/ad780d50e6772c11162d8048c9e1354bbecccf8f/LeanPool/HubbleInterfaceReadout
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.HubbleInterfaceReadout.discrepancy_inverse_distance`,
  `LeanPool.HubbleInterfaceReadout.two_distance_identification`,
  `LeanPool.HubbleInterfaceReadout.three_distance_consistency`,
  `LeanPool.HubbleInterfaceReadout.distance_tolerance_threshold`,
  `LeanPool.HubbleInterfaceReadout.evolution_closed_form`,
  `LeanPool.HubbleInterfaceReadout.evolution_distance_ratio_invariant`,
  `LeanPool.HubbleInterfaceReadout.tolerance_attainment_evolution`,
  `LeanPool.HubbleInterfaceReadout.finite_arrival_obstruction`,
  `LeanPool.HubbleInterfaceReadout.driven_offset_attainment`,
  `LeanPool.HubbleInterfaceReadout.gain_regimes`,
  `LeanPool.HubbleInterfaceReadout.channel_discrimination`,
  `LeanPool.HubbleInterfaceReadout.sigma_identification`,
  `LeanPool.HubbleInterfaceReadout.single_distance_obstruction`,
  `LeanPool.HubbleInterfaceReadout.falsification_kill_criteria`,
  `LeanPool.HubbleInterfaceReadout.capstone_hubble_interface_readout`,
  `LeanPool.HubbleInterfaceReadout.interval_bounds_sharp`,
  `LeanPool.HubbleInterfaceReadout.interval_sign_determination`,
  `LeanPool.HubbleInterfaceReadout.interval_third_distance_between`,
  `LeanPool.HubbleInterfaceReadout.interval_third_distance_beyond`,
  `LeanPool.HubbleInterfaceReadout.interval_separation_uncertainty`,
  `LeanPool.HubbleInterfaceReadout.readout_offset_interval_iff`,
  `LeanPool.HubbleInterfaceReadout.readout_joint_feasibility_iff`,
  `LeanPool.HubbleInterfaceReadout.readout_offset_identifiable_iff`
Tags: mathematical-physics, cosmology, interface, falsification
MSC: 85A05, 85A15
-/
/-!
# HubbleInterfaceReadout

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Hubble
relation and the specified dynamics.

Known relation: recession speed is expansion rate
times distance. Candidate: an interface offset speed
added to the Hubble term makes the apparent
expansion rate at distance `d` equal the declared
rate plus offset over distance, so the discrepancy
falls in exact inverse proportion to distance,
keeps one sign, is identified exactly by readouts
at two distinct distances, and is falsified by a
third readout breaking the exact consistency
condition. Offset relaxation evolution attains
strictly below each positive tolerance at stable gain, exact finite arrival
only from zero offset or unit gain, gain regimes
exact, independent-channel discrimination and
single-distance and coupling-width obstructions
proved, kill criteria exact. Interval-valued readouts
give sharp attained bounds on rate and offset, determine a strict offset sign from disjoint
readout bands, and give third-distance prediction intervals whose overlap
with a third readout interval is exactly feasibility.
Background: Joseph
Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY
4.0, distinct from this Apache-2.0 source. C19
foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19 result
used. Physical realization remains open.
-/

/-!
## Static and timed interval readouts

The static interval results use two positive distances and a common offset.
They give sharp projection bounds on rate and offset and a compatibility test
for a third interval between or beyond the two distances. Degenerate point
intervals are allowed.

The timed results constrain one initial offset across a finite family of
observations with known gain and nonzero distances. Their sensitivities use
the relaxation factor at the observation times. The resulting interval
includes every feasible offset within the supplied parameter bounds, with
separate tests for equal sensitivities and for unique identification.
-/
