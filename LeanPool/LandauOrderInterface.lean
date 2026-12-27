/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LandauOrderInterface.Attainment
public import LeanPool.LandauOrderInterface.Basic
public import LeanPool.LandauOrderInterface.Evolution
public import LeanPool.LandauOrderInterface.Falsification
public import LeanPool.LandauOrderInterface.Interval
public import LeanPool.LandauOrderInterface.Regimes

/-!
# LandauOrderInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Landau
relation and the specified dynamics.

Known relation: Landau free energy in the squared
order parameter `u = m^2` is `a u / 2 + b u^2 / 4`
with `b > 0`; minimizer `-a / b` ordered and zero
disordered, minimum energy `-a^2 / (4 b)` ordered,
curvature `-2 a` ordered against `a` disordered;
the Landau record is cited qualitatively only with
no measured value used and no DOI asserted.
Candidate: an interface of width `sigma` against
scale `H` shifts the quadratic coefficient by
`C sigma / (H + sigma)` from declared sharp
temperature distance `t`, so ordering survives
exactly below a critical width, interval readouts
force sharp bounds, relaxation attains the fixed
point to every tolerance, exact finite arrival is
obstructed, and exact kill criteria are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
