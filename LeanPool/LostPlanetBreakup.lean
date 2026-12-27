/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LostPlanetBreakup.Attainment
public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.Evolution
public import LeanPool.LostPlanetBreakup.Falsification
public import LeanPool.LostPlanetBreakup.Regimes

/-!
# LostPlanetBreakup

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known relations
and the specified dynamics.

A planet pushed far from its sun is tested by sign.
Solar gravity, tide, and flux fall with distance while
self-gravity and escape do not contain distance, so
distance alone stabilizes and lack of the sun's gravity
cannot break the body in this model. Breakup is a
gravity-hesitance width crossing an exact threshold:
effective self-gravity scaled by `H / (H + sigma)`
against declared internal stress. Drift attains breakup
in finite steps, shedding and fragment cascade conserve
mass, inward-rising activity carries the comet-channel
sign opposite to far-loss breakup, margin identifies
width exactly, and readout cannot identify distance.
Whether any comet or meteor is a dead planet fragment
is not claimed and remains open. Background: Joseph
Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. C19 foundation
is Greg D. Partin's construction, credited distinctly;
not a coauthor, no C19 result used.
-/
