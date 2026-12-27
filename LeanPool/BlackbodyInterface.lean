/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BlackbodyInterface.Attainment
public import LeanPool.BlackbodyInterface.Basic
public import LeanPool.BlackbodyInterface.Evolution
public import LeanPool.BlackbodyInterface.Falsification
public import LeanPool.BlackbodyInterface.Interval
public import LeanPool.BlackbodyInterface.Regimes

/-!
# BlackbodyInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known blackbody
relations and the specified dynamics.

Known relations: blackbody flux is a declared
coefficient times the fourth power of temperature,
and peak wavelength times temperature is a declared
coefficient; the blackbody record
(Stefan-Boltzmann flux law and Wien displacement
law) is cited qualitatively only with no measured
value used and no DOI asserted. Candidate: an
interface of width sigma softens effective
temperature by scale over scale plus sigma, so flux
falls below sharp by the fourth power of the
softening share while peak wavelength rises above
sharp by its reciprocal, and the two readouts must
agree: flux times the fourth power of peak
wavelength is exactly the flux coefficient times
the fourth power of the peak coefficient,
independent of temperature, scale, and width.
Interval readouts force sharp bounds, the
temperature ramp crosses every flux and peak
target in finite steps with exact accumulation and
no invariant drift, tolerance and driven targets
are attained, exact arrival at zero effective
temperature is obstructed, and exact kill criteria
are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
