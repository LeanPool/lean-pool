/-
Copyright (c) 2026 Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ahmed Bou-Rabee
-/

/-
Modified for Critical2DKPZ, 2026.
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout.

This file includes code from Lattice-Probability, copyright 2026 Ahmed Bou-Rabee.
The earlier file is licensed under Apache-2.0.
https://github.com/nitromannitol/Lattice-Probability/blob/9d44b4d4670df393bb86ac5a4e042f215001cddf/LatticeProb/Site.lean
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-! # The integer lattice and its nearest-neighbour averaging operator

Sites in dimension `d` are functions `Fin d → ℤ`; the walk operator averages over
the `2d` signed coordinate directions. -/

@[expose] public section

namespace LatticeProb

/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The unit vector in direction `i`. -/
def unit {d : ℕ} (i : Fin d) : Site d := Pi.single i 1




/-- The sum of `u` over the neighbours of `x`, direction by direction. -/
def nbrSum {d : ℕ} (u : Site d → ℝ) (x : Site d) : ℝ :=
  ∑ i : Fin d, (u (x + unit i) + u (x - unit i))

/-- The simple random walk operator `(P u)(x) = (1/2d) ∑_{y ∼ x} u(y)`. -/
noncomputable def walkOp {d : ℕ} (u : Site d → ℝ) (x : Site d) : ℝ :=
  nbrSum u x / (2 * d)




end LatticeProb

end
