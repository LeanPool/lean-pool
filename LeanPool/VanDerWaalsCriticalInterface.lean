/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VanDerWaalsCriticalInterface.Attainment
public import LeanPool.VanDerWaalsCriticalInterface.Basic
public import LeanPool.VanDerWaalsCriticalInterface.Evolution
public import LeanPool.VanDerWaalsCriticalInterface.Falsification
public import LeanPool.VanDerWaalsCriticalInterface.Interval
public import LeanPool.VanDerWaalsCriticalInterface.Regimes

/-!
# VanDerWaalsCriticalInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known van der
Waals relation and the specified dynamics.

Known relation: pressure equals R T over V minus b,
minus a over V squared, with critical volume three
b, critical pressure a over twenty-seven b squared,
and critical temperature eight a over twenty-seven
R b; the reduced equation is universal and the
critical invariant is three eighths. The van der
Waals record is cited qualitatively only with no
measured value used and no DOI asserted. Candidate:
an interface of width sigma adds to the excluded
volume, so width kills condensation at a declared
temperature exactly past a critical width, while
the reduced equation and invariant do not move.
Interval readouts force sharp attainable bounds,
ramps cross in finite steps, every tolerance is
attained, exact finite arrival is obstructed, and
exact kill criteria are proved. Background: Joseph
Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY
4.0, distinct from this Apache-2.0 source. C19
foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19 result
used. Physical realization remains open.
-/
