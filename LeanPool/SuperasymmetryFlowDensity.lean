/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SuperasymmetryFlowDensity.Attainment
public import LeanPool.SuperasymmetryFlowDensity.Basic
public import LeanPool.SuperasymmetryFlowDensity.Evolution
public import LeanPool.SuperasymmetryFlowDensity.Falsification
public import LeanPool.SuperasymmetryFlowDensity.Regimes

/-!
# SuperasymmetryFlowDensity

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known flux
relation and the specified dynamics.

Superasymmetry is symmetry relative to density and
flow rate. Two sectors carry densities `x` and `y`
and flow rates `u` and `v`. The known relation is
flux: density times flow rate. Balance is equal
flux, `x * u = y * v`, not equal density. At balance
the apparent density asymmetry is exactly the
negative of the flow asymmetry, so unequal densities
can be the symmetric state and equal densities can
be the asymmetric one. A declared-gain transfer step
conserves total density exactly and multiplies the
flux imbalance by exactly `1 - g` per step, evolving
toward the unique balanced state at the same total.
Exact closed forms, asymmetry evolution, dissipation,
tolerance attainment, finite-arrival
characterization, driven attainment, critical and
unstable gain regimes, positivity, swap and scaling
symmetry, readout obstruction, and falsification
kill criteria. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
