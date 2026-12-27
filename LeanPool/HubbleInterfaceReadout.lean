/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.HubbleInterfaceReadout.Attainment
public import LeanPool.HubbleInterfaceReadout.Basic
public import LeanPool.HubbleInterfaceReadout.Evolution
public import LeanPool.HubbleInterfaceReadout.Falsification
public import LeanPool.HubbleInterfaceReadout.Interval
public import LeanPool.HubbleInterfaceReadout.Regimes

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
every tolerance at stable gain, exact finite arrival
only from zero offset or unit gain, gain regimes
exact, independent-channel discrimination and
single-distance and coupling-width obstructions
proved, kill criteria exact. Interval-valued readouts
give sharp attained bounds on rate and offset, sign
decisiveness exactly from interval disjointness, and
third-distance prediction intervals whose overlap
with a third readout interval is exactly feasibility.
Background: Joseph
Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY
4.0, distinct from this Apache-2.0 source. C19
foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19 result
used. Physical realization remains open.
-/
