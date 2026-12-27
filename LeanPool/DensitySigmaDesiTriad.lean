/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaDesiTriad.Attainment
public import LeanPool.DensitySigmaDesiTriad.Basic
public import LeanPool.DensitySigmaDesiTriad.Evolution
public import LeanPool.DensitySigmaDesiTriad.Falsification
public import LeanPool.DensitySigmaDesiTriad.Regimes

/-!
# DensitySigmaDesiTriad

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known channel
relations and the specified dynamics.

Density is the sector, sigma is the width, the DESI
beat is the timing readout. Three channels each
estimate the same dimensionless width ratio and are
coupled: each estimate is pulled toward the other
two by a declared gain, evolving toward consensus,
sigma being consensus times a declared scale. Exact
invariant, deviation factor `1 - 3 * g`, closed
forms, variance dissipation, tolerance attainment,
finite-arrival characterization, driven attainment,
critical and unstable regimes, dropout-channel bias,
cross-channel prediction at consensus, drop-one
obstruction, and falsification kill criteria.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. DESI credited for
beat timing context only; no DESI data value used.
Physical realization remains open.
-/
