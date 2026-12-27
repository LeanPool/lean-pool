/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LightBounceMassFeedback.Attainment
public import LeanPool.LightBounceMassFeedback.Basic
public import LeanPool.LightBounceMassFeedback.Evolution
public import LeanPool.LightBounceMassFeedback.Falsification
public import LeanPool.LightBounceMassFeedback.Regimes

/-!
# LightBounceMassFeedback

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known channel
relations and the specified dynamics.

Light bounce and mass difference effect one another:
both channels read the same boundary width `sigma`,
each channel's width estimate pulls the other by a
declared gain, and `sigma` is the consensus width
the coupled pair evolves toward, not a static input.
Distinct from GravityHesitanceAtmosphere, where the
width is fixed and each channel identifies it one
way. Here the coupling is the object: mutual motion
proved with exact size, exact invariant, disagreement
multiplied by exactly `1 - a - b` per step, closed
forms, variance dissipation, consensus attainment,
critical and unstable gain regimes, one-way and
feedback-off cases, driven attainment, cross-channel
prediction at consensus, one-channel obstruction,
and exact falsification kill criteria. Light bounce
is BounceInterface effective reflection, imported and
reused. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
