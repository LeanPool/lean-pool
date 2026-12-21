/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-! # Basic -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
/-- Integer indicator of a proposition. -/
def bit (p : Prop) : ℤ := if p then 1 else 0

open scoped Classical in
/-- Undirected adjacency obtained by forgetting the orientation of an arc. -/
def adj (G : V → V → Prop) (u v : V) : Prop := G u v ∨ G v u

open scoped Classical in
/-- The relation has no loops and no oppositely directed arcs between the same vertices. -/
def oriented (G : V → V → Prop) : Prop :=
  (∀ u, ¬ G u u) ∧ (∀ u v, G u v → ¬ G v u)

open scoped Classical in
/-- The relation contains no directed four-cycle on distinct vertices with both diagonals
absent. -/
def clean (G : V → V → Prop) : Prop :=
  ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G a b ∧ G b c ∧ G c d ∧ G d a ∧ ¬ G a c ∧ ¬ G c a ∧ ¬ G b d ∧ ¬ G d b

open scoped Classical in
/-- The relation is symmetric and loopless. -/
def symm0 (R : V → V → Prop) : Prop :=
  (∀ u, ¬ R u u) ∧ (∀ u v, R u v → R v u)

open scoped Classical in
/-- The number of outgoing neighbours of `u` in `S`, as an integer. -/
def deg (R : V → V → Prop) (S : Finset V) (u : V) : ℤ :=
  ∑ v ∈ S, bit (R u v)

open scoped Classical in
/-- The number of ordered arcs of the relation induced on `S`. -/
def arcs (R : V → V → Prop) (S : Finset V) : ℤ :=
  ∑ u ∈ S, deg R S u

open scoped Classical in
/-- The sum of squares of the degrees within `S`. -/
def squares (R : V → V → Prop) (S : Finset V) : ℤ :=
  ∑ u ∈ S, (deg R S u) ^ 2

open scoped Classical in
/-- The sum of the ordered triangle indicator on `S`, which counts each undirected triangle six
times. -/
def tri6 (R : V → V → Prop) (S : Finset V) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, bit (R u v) * bit (R u w) * bit (R v w)

open scoped Classical in
/-- The shadow functional formed from twice the degree-square sum minus the ordered triangle
count. -/
def phi2 (R : V → V → Prop) (S : Finset V) : ℤ :=
  2 * squares R S - tri6 R S

open scoped Classical in
/-- The number of missing undirected edges across `A` and `B`. -/
def miss (G : V → V → Prop) (A B : Finset V) : ℤ :=
  ∑ u ∈ A, ∑ v ∈ B, bit (¬ adj G u v)

open scoped Classical in
/-- The edit count for replacing the shadow on two disjoint parts by a complete bipartite graph.
-/
def err (G : V → V → Prop) (A B : Finset V) : ℤ :=
  arcs G A + arcs G B + miss G A B

open scoped Classical in
/-- The relation of pairs that disagree with the complete bipartite shadow on `A` and `B`. -/
def jj (G : V → V → Prop) (A B : Finset V) (u v : V) : Prop :=
  ((u ∈ A ∧ v ∈ A ∨ u ∈ B ∧ v ∈ B) ∧ adj G u v) ∨
  ((u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) ∧ ¬ adj G u v)

open scoped Classical in
/-- The nonnegative quadratic penalty for out-degree `h` below threshold `r`. -/
def cost (r h : ℤ) : ℤ :=
  max 0 (r - h) * max 0 (r - 1 - h)

open scoped Classical in
/-- The total directed penalty on `S` at threshold `r`. -/
def qsum (G : V → V → Prop) (S : Finset V) (r : ℤ) : ℤ :=
  ∑ u ∈ S, cost r (deg G S u)

open scoped Classical in
/-- The sum of the untruncated quadratic penalties for out-degrees relative to `n`. -/
def deficit (G : V → V → Prop) (S : Finset V) (n : ℤ) : ℤ :=
  ∑ u ∈ S, (n - deg G S u) * (n - deg G S u - 1)

open scoped Classical in
/-- The shadow side of the exact deficit identity in the divisible-order argument. -/
def h3 (G : V → V → Prop) (S : Finset V) (n : ℤ) : ℤ :=
  3 * squares (adj G) S - 6 * n * arcs G S - 2 * tri6 (adj G) S - 6 * n ^ 3

open scoped Classical in
/-- The product of the two part excesses above `n`, minus the bipartite edit count. -/
def score (G : V → V → Prop) (A B : Finset V) (n : ℤ) : ℤ :=
  ((A.card : ℤ) - n) * ((B.card : ℤ) - n) - err G A B

open scoped Classical in
/-- The bipartite core score weighted by the total excess of the two parts. -/
def pot (G : V → V → Prop) (A B : Finset V) (n : ℤ) : ℤ :=
  ((A.card : ℤ) + (B.card : ℤ) - 2 * n) * score G A B n

open scoped Classical in
theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by
  unfold bit
  split <;> norm_num

open scoped Classical in
theorem bit_le_one (p : Prop) : bit p ≤ 1 := by
  unfold bit
  split <;> norm_num

open scoped Classical in
theorem deg_nonneg (R : V → V → Prop) (S : Finset V) (u : V) :
    0 ≤ deg R S u := sum_nonneg fun _ _ => bit_nonneg _

open scoped Classical in
theorem arcs_nonneg (R : V → V → Prop) (S : Finset V) :
    0 ≤ arcs R S := sum_nonneg fun _ _ => deg_nonneg _ _ _

open scoped Classical in
theorem miss_nonneg (G : V → V → Prop) (A B : Finset V) :
    0 ≤ miss G A B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nonneg _

open scoped Classical in
theorem err_nonneg (G : V → V → Prop) (A B : Finset V) :
    0 ≤ err G A B := add_nonneg (add_nonneg (arcs_nonneg _ _) (arcs_nonneg _ _))
      (miss_nonneg _ _ _)

open scoped Classical in
theorem adj_symm0 {G : V → V → Prop} (h : oriented G) : symm0 (adj G) := by
  refine ⟨fun u => ?_, fun _ _ h => Or.symm h⟩
  exact fun e => e.elim (h.1 u) (h.1 u)

open scoped Classical in
theorem bit_adj {G : V → V → Prop} (h : oriented G) (u v : V) :
    bit (adj G u v) = bit (G u v) + bit (G v u) := by
  by_cases hu : G u v
  · simp [bit, adj, hu, h.2 _ _ hu]
  · simp [bit, adj, hu]

end Fdf
