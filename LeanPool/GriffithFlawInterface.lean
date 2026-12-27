/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GriffithFlawInterface.Attainment
public import LeanPool.GriffithFlawInterface.Basic
public import LeanPool.GriffithFlawInterface.Evolution
public import LeanPool.GriffithFlawInterface.Falsification
public import LeanPool.GriffithFlawInterface.Interval
public import LeanPool.GriffithFlawInterface.Regimes

/-!
# GriffithFlawInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Griffith
energy-balance relation and the specified dynamics.

Known relation: total crack energy balances elastic
release quadratic in crack length against surface
cost linear in crack length, stable below a critical
length and unstable past it. The fracture record is
cited qualitatively only with no measured value used
and no DOI asserted. Candidate physical picture with
derived width law: an interface flaw of width sigma
in a specimen of size H under declared stress s,
modulus E, and surface energy g, with reduced
energy landscape declared openly including its
prefactor convention. Completing the square derives
critical width g E over s squared as the unique
energy maximum and slope zero, barrier g squared E
over s squared, and pinned relations drive times
critical width equals g and barrier equals g times
critical width; the width law is proved, not
stipulated by substitution. Slope verdict flips
exactly at critical width while the pinned barrier
relation holds at every stress. Admissible regimes
are exact: zero stress never flips, zero surface
energy is unstable at every positive width, critical
width below specimen size flips inside the specimen,
and critical width at or beyond specimen size means
no flip inside it. Declared crack-orbit and ramp
dynamics are separate from physical interpretation.
Interval readouts force sharp attainable bounds
intersected with the specimen range, orbits cross
every bound in finite steps, exact finite arrival
at critical width is obstructed, driven energy
targets carry an exact rational-square
characterization, and exact kill criteria are
proved. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
