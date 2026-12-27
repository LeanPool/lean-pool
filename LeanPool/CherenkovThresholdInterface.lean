/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CherenkovThresholdInterface.Attainment
public import LeanPool.CherenkovThresholdInterface.Basic
public import LeanPool.CherenkovThresholdInterface.Evolution
public import LeanPool.CherenkovThresholdInterface.Falsification
public import LeanPool.CherenkovThresholdInterface.Interval
public import LeanPool.CherenkovThresholdInterface.Regimes

/-!
# CherenkovThresholdInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Cherenkov
relation and the specified dynamics.

Known relation: a charged particle radiates in a
medium of refractive index n exactly when
beta * n > 1, beta speed over light speed a declared
input in (0, 1); cone cos squared =
1 / (beta * n) squared and Frank-Tamm yield factor
sin squared = 1 - 1 / (beta * n) squared, declared
coefficient absorbing constants; the Cherenkov
record is cited qualitatively only with no measured
value used and no DOI asserted. Candidate: sharp
index excess e > 0 declared, width sigma against
scale H softens the excess by H / (H + sigma), index
1 + e * H / (H + sigma). Width raises threshold
speed, shrinks cone and yield, and past the exact
critical width kills radiation entirely while the
sharp medium still radiates; cone squared plus
yield factor is one exactly and threshold and load
readouts recover width exactly. Interval readouts
force sharp bounds, ramps cross in finite steps,
exact finite arrival is obstructed, and exact kill
criteria are proved. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. C19
foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19 result
used. Physical realization remains open.
-/
