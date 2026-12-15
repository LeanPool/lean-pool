/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksCutsGeometryAux

/-!
# Displacement bounds in Lemma 7.3 (`access:selected-cuts`)

Source: Part V, Lemma 7.3 and Section 7.3 ("Place successive marks on a continuous lattice walk at
its first exits to
max-distance `K` from the preceding mark. Apart from end fragments of diameter `O(K)` one may cut at
a vertex on a
selected wall within `H_m` of each mark. Consecutive cuts then have displacement between `K/2` and
`2K`, and their
intervening piece has diameter `O(K)`. … The preceding mark is at distance `K`, so this visit is
later. … The selected
portions belong to disjoint chronological intervals between successive marks. The displacement
bounds follow from
`K ± 2H_m`. The piece from one cut to the next lies within `K + 2H_m + 2 < 3K` of the lower corner
of its initial cut
cell.").
Deterministic. `ξ k` is the `(A,B)` position of the `k`-th vertex of a walk with `len` steps (in
scaled space; each
step moves at most `1`, true for `n` large), `‖·‖` the maximum norm. Marks `mk 0 = 0 < mk 1 < …` are
the first exits
to distance `K` from the preceding mark; `e i` is the last index before `mk i` at distance `≥ H`
from it ("last
preceding visit to the boundary of its `H`-square"), and the cut `c i` of the `i`-th mark is any
index of the terminal
arc `e i ≤ c i ≤ mk i` (it exists on the selected wall by `markCut_exists`). If `K ≥ 4H + 8` and `H
≥ 1`: the terminal
arcs follow the preceding marks (`mk (i-1) < e i`, so the cut intervals are chronologically disjoint
and ordered), cuts
are within `H + 1` of their marks, consecutive cuts have displacement in `[K/2, 2K]`, and the piece
between them
stays within `K + 2H + 2` of the first cut.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement

/-- Marks at first exits and cuts in the terminal arcs: displacement and diameter bounds (Part V,
Section 7.3).
-/
theorem marks_cuts_geometry (K H : ℕ) (hHK : 4 * H + 8 ≤ K) (hH : 1 ≤ H)
    (ξ : ℕ → Fin 2 → ℝ) (len : ℕ) (hstep : ∀ k, k < len → ‖ξ (k + 1) - ξ k‖ ≤ 1)
    (r : ℕ) (mk : ℕ → ℕ) (hm0 : mk 0 = 0)
    (hmk : ∀ i, i < r →
      IsLeast {k | mk i < k ∧ k ≤ len ∧ (K : ℝ) ≤ ‖ξ k - ξ (mk i)‖} (mk (i + 1)))
    (e c : ℕ → ℕ)
    (he : ∀ i, 1 ≤ i → i ≤ r →
      IsGreatest {k | k < mk i ∧ (H : ℝ) ≤ ‖ξ k - ξ (mk i)‖} (e i))
    (hc : ∀ i, 1 ≤ i → i ≤ r → e i ≤ c i ∧ c i ≤ mk i) :
    (∀ i, 1 ≤ i → i ≤ r → mk (i - 1) < e i) ∧
    (∀ i, 1 ≤ i → i ≤ r → ‖ξ (c i) - ξ (mk i)‖ < (H : ℝ) + 1) ∧
    (∀ i, 1 ≤ i → i < r →
      (K : ℝ) / 2 ≤ ‖ξ (c (i + 1)) - ξ (c i)‖ ∧ ‖ξ (c (i + 1)) - ξ (c i)‖ ≤ 2 * (K : ℝ)) ∧
    (∀ i, 1 ≤ i → i < r → ∀ k, c i ≤ k → k ≤ c (i + 1) →
      ‖ξ k - ξ (c i)‖ ≤ (K : ℝ) + 2 * (H : ℝ) + 2) := by
  exact MarksCutsGeometryAux.marks_cuts_geometry_of_one_le K H hHK hH ξ len hstep r mk hm0 hmk e c
    he hc

end AhlbergHoffman.Strict.Improvement
