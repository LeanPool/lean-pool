/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CapillaryRiseInterface.Attainment
public import LeanPool.CapillaryRiseInterface.Basic
public import LeanPool.CapillaryRiseInterface.Evolution
public import LeanPool.CapillaryRiseInterface.Falsification
public import LeanPool.CapillaryRiseInterface.Interval
public import LeanPool.CapillaryRiseInterface.Regimes

/-!
# CapillaryRiseInterface

Original Lean formalization by Joseph Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known capillary
pressure-balance relation and the specified
dynamics.

Known relation: in a capillary pore the column
rises until hydrostatic load balances capillary
drive. The capillary record is cited qualitatively
only with no measured value used and no DOI
asserted. Candidate physical picture with derived
width law: an interface pore of width sigma with
declared capillary drive A, specified balance
sigma * h = A. The balance forces a unique
equilibrium height, a critical width where the
rise exactly meets a declared demand, and a
verdict flip across it while sigma times height
stays pinned at A. Column dynamics are driven by
the imbalance itself, so the fixed point and
geometric approach are derived. Admissible regimes
are exact: positive drive rises, zero drive gives
zero height, negative drive depresses, nonpositive
demand is met by any positive rise, nonpositive
drive never meets positive demand, and zero width
is degenerate. Interval readouts are intersected
with the feasible positive range, including the
unbounded-width case only when lo ≤ 0 < hi, separate from bounded 0 < lo readouts. Fixed-width evolution reuses merged PreparedStability relaxIter and geomPow; gain two at lam = 2 is an exact two-cycle. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. C19
foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19 result
used. Physical realization remains open.
-/
