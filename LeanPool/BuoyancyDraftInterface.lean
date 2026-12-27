/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BuoyancyDraftInterface.Attainment
public import LeanPool.BuoyancyDraftInterface.Basic
public import LeanPool.BuoyancyDraftInterface.Evolution
public import LeanPool.BuoyancyDraftInterface.Falsification
public import LeanPool.BuoyancyDraftInterface.Interval
public import LeanPool.BuoyancyDraftInterface.Regimes

/-! BuoyancyDraftInterface

Original Lean formalization by Joe Bolle with Kai, Apache-2.0. Candidate
model only. Claims only what Lean proves. No added numbers: every
quantity is a declared input or falls out of the known buoyancy balance
relation and the specified dynamics.

Known relation: a floating specimen displaces fluid whose mass balances
the specimen mass. The buoyancy record is cited qualitatively only with
no measured value used and no DOI asserted. Candidate physical picture
with derived width law: a specimen of height H composed of bulk density
a over thickness H - sigma and interface density c over width sigma, in
fluid of declared density f, specified balance f * d = mass. Composition
and balance force a unique equilibrium draft, a critical width where
draft exactly meets specimen height, and a float verdict flip across it
while fluid density times draft stays pinned at composed mass. Draft
dynamics are driven by the imbalance itself, so the fixed point and
geometric approach are derived. Admissible regimes are exact: heavy
interface sinks past critical width, light interface flips the other
way, light-enough layers always float, dense layers never float, and
zero fluid density is degenerate. Interval readouts are intersected with
the feasible specimen range. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this Apache-2.0
source. C19 foundation is Greg D. Partin's construction, credited
distinctly; not a coauthor, no C19 result used. Physical realization
remains open.
-/
