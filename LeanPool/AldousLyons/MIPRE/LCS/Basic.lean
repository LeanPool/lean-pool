/-
Copyright (c) 2026 Sean Perazzolo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sean Perazzolo
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Sum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import LeanPool.AldousLyons.MIPRE.Tactics

/-!
# Linear Constraint System (LCS) Game Layout

This module defines the basic geometric structure of a Linear Constraint System (LCS) game.
An LCS game is defined by a set of binary variables and a set of linear equations
over $\mathbb{F}_2$.

## Key Definitions
- `Layout`: The structure describing the relationship between equations and variables.
- `Layout.Assignment`: A local mapping of values to variables in a specific equation.
- `Game`: The specification of the right-hand sides of the linear equations.
-/

@[expose] public section

namespace MIPRE.LCS


/-- The layout of a binary linear constraint system: `r` equations over `s` variables,
with `V i` the set of variables occurring in equation `i`. -/
structure Layout where
  /-- The number of equations. -/
  r : ℕ
  /-- The number of variables. -/
  s : ℕ
  /-- The support of each equation: `V i` is the set of variables occurring in equation `i`. -/
  V : Fin r → Finset (Fin s)

/-- A local assignment of `𝔽₂`-values to the variables of equation `i`. -/
abbrev Layout.Assignment (G : Layout) (i : Fin G.r) : Type :=
  (G.V i) → ZMod 2

/-- An LCS game over the layout `G`, given by the right-hand sides of the equations. -/
structure Game (G : Layout) where
  /-- The right-hand side of each equation. -/
  b : Fin G.r → ZMod 2

/-- A full binary linear system with explicit coefficient matrix and right-hand side. -/
structure LinearSystem where
  /-- The question and variable indexing for the linear system. -/
  layout : Layout
  /-- The coefficient matrix, indexed by constraints and variables. -/
  A : Fin layout.r → Fin layout.s → ZMod 2
  /-- The right-hand side of each constraint. -/
  b : Fin layout.r → ZMod 2

namespace Game

/-- Recover the explicit binary linear system encoded by a support-only LCS game. -/
def toLinearSystem {G : Layout} (game : Game G) : LinearSystem where
  layout := G
  A i j := if j ∈ G.V i then 1 else 0
  b := game.b

end Game

end MIPRE.LCS

end
