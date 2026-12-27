/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiffusionWidthInterface.Attainment
public import LeanPool.DiffusionWidthInterface.Basic
public import LeanPool.DiffusionWidthInterface.Evolution
public import LeanPool.DiffusionWidthInterface.Falsification
public import LeanPool.DiffusionWidthInterface.Interval
public import LeanPool.DiffusionWidthInterface.Regimes

/-!
# DiffusionWidthInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known diffusion
relation and the specified dynamics.

Known relation: mean-squared displacement grows
linearly in time with a declared sharp coefficient
absorbing known constants; the Brownian-motion
record (Einstein 1905, DOI 10.1002/andp.19053220806)
is cited qualitatively only with no measured value
used. Candidate: displacement reads through an
interface of width sigma, so the readout carries a
constant intercept sigma squared above sharp, the
fractional excess falls with time, two readouts
recover slope and squared width exactly while a
single readout cannot split coefficient, width, and
time, interval readouts force sharp bounds, the
discrete walk and its accumulation have exact closed
forms, targets are crossed in finite steps, exact
arrival is characterized, and exact kill criteria
are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
