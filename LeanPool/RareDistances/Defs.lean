/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import Mathlib.Topology.MetricSpace.Basic

/-!
The number of rare distances grows without bound (Erdős problem 132, second part).

Basic definitions, valid in any metric space: pairs at a given distance, the
distance set, rare and rich distances, the count `R(A)`, and the statement of
the main theorem.
-/

@[expose] public section

open Finset

namespace RareDistances

variable {α : Type*} [MetricSpace α]

open scoped Classical in
/-- The ordered pairs of distinct points of `A` at distance `d`.

Each unordered pair is counted twice, so "at most `n` unordered pairs" is
`#(pairsAt A d) ≤ 2 * n`. -/
noncomputable def pairsAt (A : Finset α) (d : ℝ) : Finset (α × α) :=
  A.offDiag.filter fun p => dist p.1 p.2 = d

open scoped Classical in
/-- The set `D` of distances between distinct points of `A`. -/
noncomputable def distSet (A : Finset α) : Finset ℝ :=
  A.offDiag.image fun p => dist p.1 p.2

open scoped Classical in
/-- A distance is *rare* if it is realised by at least one and at most `n = #A`
unordered pairs of points of `A`. -/
def IsRare (A : Finset α) (d : ℝ) : Prop :=
  d ∈ distSet A ∧ #(pairsAt A d) ≤ 2 * #A

open scoped Classical in
/-- A distance is *rich* if it is realised by more than `n = #A` unordered pairs. -/
def IsRich (A : Finset α) (d : ℝ) : Prop :=
  2 * #A < #(pairsAt A d)

open scoped Classical in
/-- The set of rare distances of `A`. -/
noncomputable def rareSet (A : Finset α) : Finset ℝ :=
  (distSet A).filter fun d => #(pairsAt A d) ≤ 2 * #A

open scoped Classical in
/-- `R(A)`: the number of rare distances of `A`. -/
noncomputable def rareCount (A : Finset α) : ℕ := #(rareSet A)

open scoped Classical in
/-- The number of distances of `A` that are strictly larger than `d`.
The `j`-th largest distance `r_j` is the element of `distSet A` of rank `j - 1`. -/
noncomputable def rank (A : Finset α) (d : ℝ) : ℕ :=
  #((distSet A).filter fun δ => d < δ)

open scoped Classical in
/-- The top-`j` lengths `r_1 > ⋯ > r_j` of `A` (fewer, if `A` has fewer than `j` distances). -/
noncomputable def topSet (A : Finset α) (j : ℕ) : Finset ℝ :=
  (distSet A).filter fun d => rank A d < j

open scoped Classical in
/-- The 2-core of the graph on `A` whose edges are the pairs at distance `d`:
the largest subset in which every point has at least two neighbours. -/
noncomputable def core (A : Finset α) (d : ℝ) : Finset α :=
  A.filter fun v => ∃ S ⊆ A, v ∈ S ∧ ∀ u ∈ S, 2 ≤ #(S.filter fun w => dist u w = d)

open scoped Classical in
/-- The degree of `v` in the 2-core. -/
noncomputable def coreDeg (A : Finset α) (d : ℝ) (v : α) : ℕ :=
  #((core A d).filter fun w => dist v w = d)

open scoped Classical in
/-- **Erdős problem 132, second part**, for a metric space `α`:
for every `K`, every sufficiently large finite set has more than `K` rare distances. -/
def RareDistancesDiverge (α : Type*) [MetricSpace α] : Prop :=
  ∀ K : ℕ, ∃ n₀ : ℕ, ∀ A : Finset α, n₀ ≤ #A → K < rareCount A

end RareDistances
