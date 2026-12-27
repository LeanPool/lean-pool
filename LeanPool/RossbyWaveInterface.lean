/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RossbyWaveInterface.Attainment
public import LeanPool.RossbyWaveInterface.Basic
public import LeanPool.RossbyWaveInterface.Evolution
public import LeanPool.RossbyWaveInterface.Falsification
public import LeanPool.RossbyWaveInterface.Interval
public import LeanPool.RossbyWaveInterface.Regimes

/-!
# RossbyWaveInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Rossby
relation and the specified dynamics.

Known relation: a barotropic Rossby wave on a beta
plane has frequency
omega = -beta * k / (k^2 + l^2 + mu), phase speed
-beta / (k^2 + l^2 + mu) always westward, and group
velocity beta * (k^2 - l^2 - mu) / (k^2 + l^2 +
mu)^2; the Rossby wave record is cited
qualitatively only with no measured value used and
no DOI asserted. Candidate: an interface of
spectral width sigma broadens the denominator in
quadrature, k^2 + l^2 + mu + sigma^2, so the phase
stays westward at every width while the group
velocity reverses sign exactly at
sigma^2 = k^2 - l^2 - mu, and the width is read
from where packet propagation flips. Interval
readouts force sharp bounds, ramps cross the
reversal threshold in finite steps and stay past,
every tolerance is attained, exact finite arrival
is obstructed, and exact kill criteria are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
