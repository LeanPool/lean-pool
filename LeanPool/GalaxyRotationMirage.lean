/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GalaxyRotationMirage.Attainment
public import LeanPool.GalaxyRotationMirage.Basic
public import LeanPool.GalaxyRotationMirage.Evolution
public import LeanPool.GalaxyRotationMirage.Falsification
public import LeanPool.GalaxyRotationMirage.Regimes

/-!
# GalaxyRotationMirage

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known circular
orbit relation and the specified dynamics.

Known relation: squared circular speed is enclosed
gravitational parameter over radius, so the baryonic
term falls outward; measured rotation curves staying
roughly flat instead is the qualitative record
(Rubin, Ford and Thonnard 1980, cited for that
record only, no measured value used). Candidate: a
density sector excess growing outward by exactly the
baryonic falloff holds the curve flat, while apparent
enclosed mass inferred from the flat level grows in
exact proportion to radius: the mirage readout.
Coupled two-shell evolution attains flatness within
every tolerance at stable gains, exact finite arrival
only from flat or critical gains, gain regimes and
budget obstruction exact, lensing below dynamics
below unit coupling, unit coupling and dynamics-only
decomposition obstructions proved, kill criteria
exact. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
