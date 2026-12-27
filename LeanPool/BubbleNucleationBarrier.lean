/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BubbleNucleationBarrier.Attainment
public import LeanPool.BubbleNucleationBarrier.Basic
public import LeanPool.BubbleNucleationBarrier.Evolution
public import LeanPool.BubbleNucleationBarrier.Falsification
public import LeanPool.BubbleNucleationBarrier.Regimes

/-!
# BubbleNucleationBarrier

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known relations
and the specified dynamics.

A bubble of one density sector nucleating inside
another, in the candidate superfluid ocean. Density
is the sector; the interface is where the surface
cost lives. The known classical nucleation relation
splits free energy into surface cost `b * R^2` minus
volume gain `a * R^3` for declared coefficients.
Critical radius `2b / 3a`, barrier `4b^3 / 27a^2`,
and zero crossing `b / a` fall out with no assigned
values. The barrier is the exact maximum on
nonnegative radius by factorization. Specified
evolution moves radius by step size times the growth
driver; deviation from critical multiplies by exactly
`1 + 3ah`, so supercritical bubbles attain every
target and turn free energy negative, subcritical
bubbles collapse through zero, and exact arrival at
critical from elsewhere is obstructed. Free energy
falls along the evolution on both sides. Scaling
laws, no-barrier regimes, and the Laplace pressure
threshold are exact. Critical radius and barrier
together identify both coefficients; either readout
alone cannot. Whether a physical density sector
realizes this nucleation dynamics remains open.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used.
-/
