/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MidpointSpiralCompanion.Basic
public import LeanPool.MidpointSpiralCompanion.Evolution
public import LeanPool.MidpointSpiralCompanion.Contraction
public import LeanPool.MidpointSpiralCompanion.Attainment
public import LeanPool.MidpointSpiralCompanion.Falsification

/-!
# MidpointSpiralCompanion: sequential midpoint spirals, finite core

Original finite-core companion by Joe Bolle with Kai (AI
assistant), directed by Joe Bolle, licensed Apache-2.0.
Claims only what Lean proves here.

Companion to, not a formalization of, Fierthraix's
original proposal "contact laws for sequential polygonal
spirals" (LeanPool issue #1556;
Fierthraix/midpoint-spirals).  No code is copied from that
repository, its contact-law theorems are not reproved,
and they are not claimed here.  Fierthraix is credited as
the original proposer throughout; Joe Bolle and Kai are
authors of this companion only.  If Fierthraix or the
maintainers prefer, this material can be folded into the
original project instead of standing beside it.

Specified system: quadrilaterals over the rational plane,
with a simultaneous midpoint step (Varignon) and a
sequential sweep step whose last replacement reads the
new first vertex.  Proved by induction on the number of
steps: centroid invariant simultaneously and drifting by
an exact sixteenth of the first edge sequentially; signed
area exactly halving with sign preserved simultaneously,
with an exact sequential correction that can flip sign;
variance and squared edge energy at least halving under
either evolution with exact slack identities; squared
diameter geometrically bounded through variance; fixed
points exactly the constant quadrilaterals, attained;
parallelogram and square equality cases attained;
triangle area and variance quartering exactly; segment
collapse in one step; no escape from the shrinking
centroid ball; and centroid-plus-area observations not
identifying the start.  Exact rational arithmetic in Lean
core, squared lengths throughout, no perimeter factor
claimed.  Background: Joseph Bolle, main paper, Zenodo
DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 Lean source; Greg D. Partin's C19 lattice
foundation (c19-core, MIT) is likewise distinct and is
not used or claimed here.

Entry point: `LeanPool.MidpointSpiralCompanion`.
-/
