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

Original finite-core companion designed, directed, and reviewed by
Joe Bolle, formalized with Kai (AI assistant), licensed Apache-2.0.
Claims only what Lean proves here.  Provenance is mixed in exactly that
sense: Joe Bolle's direction, design, and review, with Kai's
formalization work; Fierthraix is credited below as original proposer,
not as an author of this companion.

This package helps the original proposer Fierthraix (LeanPool issue
#1543, "Hankel determinants of triangular resistor grids";
Fierthraix/triangular-resistor-hankel, developed with OpenAI Codex for
Fierthraix). No code is copied from that repository, its Hankel
determinant theorem is not reproved, and it is not claimed here.
Fierthraix is credited as the original proposer throughout; Joe Bolle
and Kai are authors of this companion only. This is a companion to
#1543, not a claim to close it, and Fierthraix should be consulted
before any submission presenting it as helping #1543.

The specified model is a dimensionless synchronous two-channel recursion
built row by row: with reference resistance `R0`, `r = G * R0` is
normalized shunt conductance, `s = R / R0` is normalized series
resistance, the state `(x, y)` consists of voltage and current ratios,
and one row applies `(x, y) |-> (x + s * y, r * x + y)` with both
increments computed from the same old state.  `Grid` proves this is not
the exact sequential series-then-shunt or shunt-then-series composition
(the cross term `r * s` is absent) and that the state determinant is
multiplied by `1 - r * s`, whereas exact sequential steps preserve it;
no passive two-port ABCD transfer or Kirchhoff grid reduction is
claimed.  The moment sequence is the dimensionless voltage-ratio
coordinate of the iterated state, and all determinants and bounds are
dimensionless. Proved here: the moment recurrence; the `2 x 2`
Hankel determinant evolution law, closed form
`(r * s) * (1 - r * s) ^ n`, sign classification, and vanishing
`3 x 3` determinant; attainment of positive, zero, and negative
regimes by explicit grids; the sharp quarter bound for the evolved
determinant with equality at `r * s = 1 / 2`; monotonicity in grid
size and in normalized shunt conductance (with the dual series-
resistance statement proved alongside); non-identifiability, since only the product
`r * s` is seen by the moments while currents differ; triangular node
and edge counts; the exact `3 x 3` determinant of an injected boundary
mode, attaining both signs; and sharp interval falsification
thresholds. Exact rational arithmetic in Lean core only: no infinite
grid, continuum limit, or claim about Fierthraix's grid theorem.
Distinctions: Fierthraix's #1543 result concerns order-`N` Hankel
determinants of normalized left-edge resistances of an actual
unit-resistor triangular grid (value `9 ^ (N * (N - 1) / 2)` for at
least `8 * N - 2` rows, Evans--Hendel section 13) and rules out an
eventual constant-coefficient recurrence for that sequence; this
companion studies only the `2 x 2` and `3 x 3` determinants of a
specified order-two synchronous recursion, so there is no contradiction
and no bridge is claimed.  It is also distinct from the
SeriesParallel companion to #1542: there is no series-parallel network
tree, leaf multiset, leaf power moment, effective resistance, or cubic
obstruction here; "moment" means a boundary voltage-ratio iterate, not
a sum of leaf resistance powers.

Entry point: `LeanPool.TriangularHankelCompanion`, which publicly
imports the core modules; `LeanPool.TriangularHankelCompanion.Imports`
additionally imports the Submission.
-/
