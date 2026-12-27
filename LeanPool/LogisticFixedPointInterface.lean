/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LogisticFixedPointInterface.Attainment
public import LeanPool.LogisticFixedPointInterface.Basic
public import LeanPool.LogisticFixedPointInterface.Evolution
public import LeanPool.LogisticFixedPointInterface.Falsification
public import LeanPool.LogisticFixedPointInterface.Interval
public import LeanPool.LogisticFixedPointInterface.Regimes

/-!
# LogisticFixedPointInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known logistic
relation and the specified dynamics.

Known relation: the logistic map r times x times
one minus x has fixed points zero and one minus
one over r, multiplier two minus r at the nonzero
fixed point, stable window one below r below
three, extinction side r below one,
period-doubling side r above three, and invariant
unit interval when r is at most four with maximum
r over four at one half; the logistic record is
cited qualitatively only with no measured value
used and no DOI asserted. Candidate: interface
width sigma against scale H softens the sharp
parameter R to R times H over H plus sigma. For R
above three, width first stabilizes then
extinguishes: the effective parameter crosses
three at width H times R minus three over three
and crosses one at the wider width H times R
minus one, with multiplier below minus one below
the first, the stable window between them, and
extinction past the second. Interval readouts
force sharp attainable bounds, orbits decay or
exit as the regime dictates, ramps cross both
critical widths in finite steps, every tolerance
is attained, exact finite arrival is obstructed,
and exact kill criteria are proved. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
C19 foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19 result
used. Physical realization remains open.
-/
