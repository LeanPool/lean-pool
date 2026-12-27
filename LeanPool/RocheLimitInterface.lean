/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RocheLimitInterface.Attainment
public import LeanPool.RocheLimitInterface.Basic
public import LeanPool.RocheLimitInterface.Evolution
public import LeanPool.RocheLimitInterface.Falsification
public import LeanPool.RocheLimitInterface.Interval
public import LeanPool.RocheLimitInterface.Regimes

/-!
# RocheLimitInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Roche
relation and the specified dynamics.

Known relation: cubed Roche distance proportional
to a declared coefficient times primary density
over satellite density, coefficient absorbing the
known constants and primary radius cubed; the
Roche record is cited qualitatively only with no
measured value used and no DOI asserted.
Candidate: interface width sigma softens the
effective primary density by scale over scale plus
sigma, shrinking the cubed Roche distance by
exactly that factor. A satellite the sharp limit
disrupts stays intact past an exact width
threshold. Interval readouts force sharp bounds,
inspiral crosses the limit in finite steps,
tolerance and driven targets are attained, exact
arrival at zero or sharp is obstructed, and exact
kill criteria are proved. Background: Joseph
Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY
4.0, distinct from this Apache-2.0 source. C19
foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19
result used. Physical realization remains open.
-/
