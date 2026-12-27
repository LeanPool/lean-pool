/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StefanFrontInterface.Attainment
public import LeanPool.StefanFrontInterface.Basic
public import LeanPool.StefanFrontInterface.Evolution
public import LeanPool.StefanFrontInterface.Falsification
public import LeanPool.StefanFrontInterface.Interval
public import LeanPool.StefanFrontInterface.Regimes

/-!
# StefanFrontInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Stefan
heat-balance relation and the specified dynamics.

Known relation: at a phase-change front, latent
heat absorbed per unit width advanced balances heat
delivered to the front. The phase-change record is
cited qualitatively only with no measured value
used and no DOI asserted. Candidate physical
picture with derived width law: an interface front
at width sigma inside a specimen of size H, with
declared latent heat L per unit width and declared
heat q delivered per step. The advance is never
stipulated by substitution: the specified balance
L * x = q forces a unique advance q / L, exact
width after any number of steps, accumulated heat
pinned to L times width gained, and melt-through
exactly when accumulated heat reaches critical
heat L * (H - sigma0). Admissible regimes are
exact: positive heat advances and melts through in
finite steps, zero heat pins the front forever,
negative heat retreats it, and zero latent heat is
degenerate, with no balance solution under nonzero
heat and every advance a solution under zero heat.
Declared front and accumulation dynamics are
separate from physical interpretation. Interval
readouts force sharp attainable bounds intersected
with the feasible heat range, exact arrival is
characterized by critical heat, driven targets are
attained inside true feasible ranges, and exact
kill criteria are proved. Background: Joseph
Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY
4.0, distinct from this Apache-2.0 source. C19
foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19 result
used. Physical realization remains open.
-/
