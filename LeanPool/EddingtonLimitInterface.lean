/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EddingtonLimitInterface.Attainment
public import LeanPool.EddingtonLimitInterface.Basic
public import LeanPool.EddingtonLimitInterface.Evolution
public import LeanPool.EddingtonLimitInterface.Falsification
public import LeanPool.EddingtonLimitInterface.Interval
public import LeanPool.EddingtonLimitInterface.Regimes

/-!
# EddingtonLimitInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Eddington
relations and the specified dynamics.

Known relation: Eddington limit luminosity is a
declared coefficient times mass over declared
opacity, coefficient absorbing known constants,
declared not assigned; Eddington limit record cited
qualitatively only with no measured value used.
Candidate: mass is the sector, sigma is the
interface width, and gravity reads effective mass
softened by scale over scale plus sigma, so the
limit and margin fall below sharp by exactly the
held-back hesitance share, blowout thresholds in
opacity and mass are exact, interval readouts force
sharp bounds, a critical readout recovers sigma
while a single critical opacity cannot split
luminosity, mass, and width, luminosity relaxation
and accumulated deviation have exact closed forms
and attain every tolerance at stable gains, a
blowout target is crossed in finite steps, and
exact kill criteria are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
