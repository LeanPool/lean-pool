/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TriangularHankelCompanion.Basic
public import LeanPool.TriangularHankelCompanion.Falsification
public import LeanPool.TriangularHankelCompanion.Grid
public import LeanPool.TriangularHankelCompanion.Hankel
public import LeanPool.TriangularHankelCompanion.Regimes

/-!
# TriangularHankelCompanion: Hankel determinants of a specified
# triangular grid, built row by row

Original finite-core companion by Joe Bolle with Kai (AI assistant),
directed by Joe Bolle, licensed Apache-2.0. Claims only what Lean proves
here.

This package helps the original proposer Fierthraix (LeanPool issue
#1543, "Hankel determinants of triangular resistor grids";
Fierthraix/triangular-resistor-hankel, developed with OpenAI Codex for
Fierthraix). No code is copied from that repository, its Hankel
determinant theorem is not reproved, and it is not claimed here.
Fierthraix is credited as the original proposer throughout; Joe Bolle
and Kai are authors of this companion only. This is a companion to
#1543, not a claim to close it, and Fierthraix should be consulted
before any submission presenting it as helping #1543.

The specified model is a triangular grid built inductively row by row:
adding a row with series resistance `r` and shunt conductance `s`
applies the transfer `(x, y) |-> (x + s * y, r * x + y)` to the
boundary state, and the moment sequence is the voltage coordinate of
the iterated state. Proved here: the moment recurrence; the `2 x 2`
Hankel determinant evolution law, closed form
`(r * s) * (1 - r * s) ^ n`, sign classification, and vanishing
`3 x 3` determinant; attainment of positive, zero, and negative
regimes by explicit grids; the sharp quarter bound for the evolved
determinant with equality at `r * s = 1 / 2`; monotonicity in grid
size and in resistance; non-identifiability, since only the product
`r * s` is seen by the moments while currents differ; triangular node
and edge counts; the exact `3 x 3` determinant of an injected boundary
mode, attaining both signs; and sharp interval falsification
thresholds. Exact rational arithmetic in Lean core only: no infinite
grid, continuum limit, or claim about Fierthraix's grid theorem.

Entry point: `LeanPool.TriangularHankelCompanion`, which publicly
imports the core modules; `LeanPool.TriangularHankelCompanion.Imports`
additionally imports the Submission.
-/
