/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RayleighTaylorInterface.Attainment
public import LeanPool.RayleighTaylorInterface.Basic
public import LeanPool.RayleighTaylorInterface.Evolution
public import LeanPool.RayleighTaylorInterface.Falsification
public import LeanPool.RayleighTaylorInterface.Interval
public import LeanPool.RayleighTaylorInterface.Regimes

/-!
# RayleighTaylorInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known
Rayleigh-Taylor relation and the specified
dynamics.

Known relation: growth rate squared is the Atwood
number times gravity times wavenumber minus a
declared tension coefficient times wavenumber
cubed; the Rayleigh-Taylor record is cited
qualitatively only with no measured value used and
no DOI asserted. Candidate: interface width mixes
both densities toward their mean, preserving the
density sum and shrinking the difference, the
effective Atwood number, and the buoyancy drive
by exactly scale over scale plus sigma, while the
tension term reading the preserved sum is
unchanged. Width cannot flip the stratification
sign, eliminates the instability past an exact
threshold only when tension is present, and never
eliminates it without tension. Interval readouts
force sharp bounds, ramps cross thresholds in
finite steps, tolerance and driven targets are
attained, exact arrival at zero or sharp is
obstructed, and exact kill criteria are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
