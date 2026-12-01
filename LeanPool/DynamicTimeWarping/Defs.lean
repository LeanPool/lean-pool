/-
Copyright (c) 2026 Srihari Maruthachalam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Srihari Maruthachalam
-/

/-
Adapted for Lean Pool from harimaruthachalam/dtw-lean at a2b27a4d28965858c655494963467ed94922ec1a.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

/- The upstream MIT license notice is reproduced in LeanPool/DynamicTimeWarping.lean. -/

module

public import Mathlib.Data.List.Chain
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Dynamic time warping: definitions

## Warping paths
* `DTW.Step p q`: cell `q` is reached from cell `p` by one of the three admissible moves
  `(1,0)`, `(0,1)`, `(1,1)`.
* `DTW.IsWarpingPath m n p`: `p : List (ℕ × ℕ)` starts at `(0,0)`, ends at `(m,n)`, and
  consecutive cells are related by `Step`. These are the boundary and step conditions; the
  See `DTW.step_iff` for the equivalent continuity and monotonicity conditions.

## Costs and the DP table
The core is stated for a cost on *cells*, `C : ℕ → ℕ → β`, where `β` is any linearly ordered
additive commutative monoid. Examples are `ℝ` and `WithTop ℝ`; the latter is used for global
constraints such as the Sakoe–Chiba band.
* `DTW.pathCost C p = ∑_{(i,j) ∈ p} C i j`.
* `DTW.table C i j`: the DP table
  `D(i,j) = C(i,j) + min(D(i-1,j-1), D(i-1,j), D(i,j-1))`, with the boundary row and column.

## DTW between two sequences
A *sequence* of length `m + 1` is a function `x : ℕ → α` of which only `x 0, …, x m` matter
(`m` is the *last index*). For a local cost `c : α → α → ℝ`:
* `DTW.localCost c x y i j = c (x i) (y j)`;
* `DTW.dtw c x y m n = table (localCost c x y) m n`.

The theorem `DTW.isLeast_table` shows that `table C m n` is the least cost of a warping path
to `(m, n)`.
-/

@[expose] public section

namespace DTW

/-- One admissible step of a warping path: right, up, or diagonal. -/
def Step (p q : ℕ × ℕ) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1)

instance : DecidableRel Step := fun _ _ => by unfold Step; infer_instance

/-- A warping path between a sequence with last index `m` and one with last index `n`:
it starts at `(0,0)`, ends at `(m,n)`, and every move is a `Step`. -/
structure IsWarpingPath (m n : ℕ) (p : List (ℕ × ℕ)) : Prop where
  head : p.head? = some (0, 0)
  last : p.getLast? = some (m, n)
  chain : p.IsChain Step

variable {β : Type*} [AddCommMonoid β]

/-- The cost of a path: the sum of the cell costs along it. -/
def pathCost (C : ℕ → ℕ → β) (p : List (ℕ × ℕ)) : β :=
  (p.map fun q => C q.1 q.2).sum

@[simp]
theorem pathCost_cons (C : ℕ → ℕ → β) (q : ℕ × ℕ) (p : List (ℕ × ℕ)) :
    pathCost C (q :: p) = C q.1 q.2 + pathCost C p := by
  simp [pathCost]

variable [LinearOrder β]

/-- The dynamic-programming table:
`D(i,j) = C(i,j) + min(D(i-1,j-1), D(i-1,j), D(i,j-1))`, with the boundary row and column. -/
def table (C : ℕ → ℕ → β) : ℕ → ℕ → β
  | 0, 0 => C 0 0
  | i + 1, 0 => table C i 0 + C (i + 1) 0
  | 0, j + 1 => table C 0 j + C 0 (j + 1)
  | i + 1, j + 1 =>
      min (table C i j) (min (table C i (j + 1)) (table C (i + 1) j)) + C (i + 1) (j + 1)

variable {α : Type*}

/-- The cell cost induced by a local cost `c` and two sequences. -/
def localCost (c : α → α → ℝ) (x y : ℕ → α) : ℕ → ℕ → ℝ := fun i j => c (x i) (y j)

/-- The DTW distance between `x` (last index `m`) and `y` (last index `n`),
computed by dynamic programming. -/
noncomputable def dtw (c : α → α → ℝ) (x y : ℕ → α) (m n : ℕ) : ℝ :=
  table (localCost c x y) m n

end DTW

end
