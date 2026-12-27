/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Attainment
public import LeanPool.VortexCoreInterface.Basic
public import LeanPool.VortexCoreInterface.Evolution
public import LeanPool.VortexCoreInterface.Falsification
public import LeanPool.VortexCoreInterface.Interval
public import LeanPool.VortexCoreInterface.Regimes

/-!
# VortexCoreInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known vortex
relations and the specified dynamics.

Known relations: a point vortex outside its core
has tangential speed given by a declared
circulation coefficient over radius, and inside a
finite core the speed rises from zero at the centre
instead of diverging; the vortex record (Rankine
combined vortex and Lamb-Oseen core profiles) is
cited qualitatively only with no measured value
used and no DOI asserted. Candidate: the interface
width sigma is the core radius and speed is the
declared coefficient times radius over radius
squared plus sigma squared. The profile peaks
exactly at radius sigma, rises strictly inside the
core, falls strictly outside it, and reads equal
speeds at reciprocal radii whose product is sigma
squared. Interval readouts force sharp bounds,
tracers shear and a radius ramp turns over at the
width, tolerance and driven targets are attained,
exact arrival at the sharp speed is obstructed,
and exact kill criteria are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
