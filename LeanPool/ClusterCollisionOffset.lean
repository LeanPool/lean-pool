/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ClusterCollisionOffset.Attainment
public import LeanPool.ClusterCollisionOffset.Basic
public import LeanPool.ClusterCollisionOffset.Evolution
public import LeanPool.ClusterCollisionOffset.Falsification
public import LeanPool.ClusterCollisionOffset.Regimes

/-!
# ClusterCollisionOffset

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known relations
and the specified dynamics.

Two clusters collide. The lensing mass centroid sits
with the collisionless sector component while the
dragged gas lags, the centroid-offset pattern measured
in merging clusters; no measured value is used here.
Known relations: the centroid is the mass-weighted
average of component positions, the collisionless
component keeps its declared speed, and the gas keeps
a declared retention fraction of its speed each step.
Offset is the mass fraction times separation, the
offset ratio is the mass ratio, separation and offset
attain every declared target while the gas stays below
its stopping distance, and one offset readout alone
identifies neither ratio nor fraction, proved as
no-function obstructions. Whether a physical density
sector realizes this dynamics remains open.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used.
-/
