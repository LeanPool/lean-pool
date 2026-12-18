/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! The normalized edge score, complete split graphs and signed degree balances. -/

@[expose] public section

noncomputable section
namespace SixthSombor
open Finset SimpleGraph

/-- The contribution of one unordered edge to the sixth Sombor index, divided by π. -/
def F (a b : ℝ) : ℝ := ((a ^ 2 - b ^ 2) / (Real.sqrt 2 + 2 * Real.sqrt (a ^ 2 + b ^ 2))) ^ 2
/-- The normalized weight is symmetric in the two degrees. -/
theorem normalizedEdgeWeight_comm (a b : ℝ) : F a b = F b a := by
  unfold F
  rw [add_comm (a ^ 2), div_pow, div_pow, ← neg_sub (b ^ 2) (a ^ 2), neg_sq]

/-- The normalized weight of an edge from degree `x` to degree `D`. -/
def Q (D x : ℝ) : ℝ := F x D
/-- The degree potential multiplied by the positive balance at that degree. -/
def g (D x : ℝ) : ℝ := x * Q D x
/-- The normalized score of the complete split graph with `n` vertices and `j` hubs. -/
def candidate (n j : ℕ) : ℝ := ((n : ℝ) - j) * g ((n : ℝ) - 1) j

/-- A hub count in the admissible range that maximizes the normalized score. -/
def Best (n j : ℕ) : Prop :=
  1 ≤ j ∧ j < n ∧ ∀ i : ℕ, 1 ≤ i → i < n → candidate n i ≤ candidate n j

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The normalized index, expressed as half the sum over directed incidences. -/
def score : ℝ :=
  (∑ v : V, ∑ w ∈ G.neighborFinset v, F (G.degree v) (G.degree w)) / 2

/-- The graph joins a clique on `H` to the edgeless graph on its complement. -/
def IsSplit (H : Finset V) : Prop :=
  ∀ v w : V, G.Adj v w ↔ v ≠ w ∧ (v ∈ H ∨ w ∈ H)

/-- The signed edge contribution, positive at the lower-degree endpoint. -/
def flow (v w : V) : ℤ :=
  if G.Adj v w then
    if G.degree v < G.degree w then 1 else if G.degree w < G.degree v then -1 else 0
  else 0

/-- The net signed edge contribution at one vertex. -/
def bal (v : V) : ℤ := ∑ w : V, flow G v w

/-- The vertices with strictly positive balance. -/
def pos : Finset V := univ.filter (fun v => 0 < bal G v)

end SixthSombor
