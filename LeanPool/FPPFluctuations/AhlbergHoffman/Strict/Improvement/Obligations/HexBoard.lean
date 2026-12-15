/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.HexBoardAux
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Chain

/-!
# The Hex theorem on a parallelogram board, the discrete core of planar separation
(`found:lem-network`)

Source: Part V, Section 4.1 ("Planar separation gives an intersection."; also Part V, Section 1,
"planar separation for crossings of a
rectangle"). Generic and combinatorial (no FPP carrier): the Hex theorem on a parallelogram board.
Colour every cell of the
board `{0..m} × {0..n}` black or white. Adjacency is the triangulated square grid: `(±1, 0)`, `(0,
±1)`, `(1, 1)`, `(-1, -1)`.
Then either there is a chain of black cells from column `0` to column `m`, or a chain of white cells
from row `0` to row `n`
(for the other diagonal the board is mirrored, `i ↦ m - i`, which exchanges the two sides but keeps
the statement).
For `m = 0` or `n = 0` the board degenerates to a line and the statement is immediate.
Proof (the Maehara/Gale route): the interface between the colours is a graph on the corners of the
board all of whose vertices have degree `0` or `2` except the two boundary terminals (triangular
cells have an odd number
of sides of each colour only at the boundary); the component of a terminal is a path
(`SimpleGraph.even_card_odd_degree_vertices`)
ending at the other terminal, and the cells on its two sides form the two chains. Used by
`planarCrossing_net`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- Hex theorem on a parallelogram board (Part V, Section 4.1). -/
theorem hexBoard (m n : ℕ) (c : Fin (m + 1) × Fin (n + 1) → Bool) :
    (∃ l : List (Fin (m + 1) × Fin (n + 1)), l ≠ [] ∧ (∀ p ∈ l, c p = true) ∧
        (l.head?.map fun p => (p.1 : ℕ)) = some 0 ∧ (l.getLast?.map fun p => (p.1 : ℕ)) = some m ∧
        l.IsChain fun p q =>
          (((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (1, 0) ∨ ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (-1,
            0) ∨
            ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (0, 1) ∨ ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (0,
              -1) ∨
            ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (1, 1) ∨ ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (-1,
              -1))) ∨
      (∃ l : List (Fin (m + 1) × Fin (n + 1)), l ≠ [] ∧ (∀ p ∈ l, c p = false) ∧
        (l.head?.map fun p => (p.2 : ℕ)) = some 0 ∧ (l.getLast?.map fun p => (p.2 : ℕ)) = some n ∧
        l.IsChain fun p q =>
          (((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (1, 0) ∨ ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (-1,
            0) ∨
            ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (0, 1) ∨ ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (0,
              -1) ∨
            ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (1, 1) ∨ ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) = (-1,
              -1))) := by
  rcases HexBoardAux.exists_reach m n c with ⟨p, hp, hend⟩ | ⟨p, hp, hend⟩
  · obtain ⟨l, hl, hc, hhead, hlast, hchain⟩ := HexBoardAux.reach_list hp
    exact Or.inl ⟨l, hl, hc, hhead, by rw [hlast]; simpa using hend, hchain⟩
  · obtain ⟨l, hl, hc, hhead, hlast, hchain⟩ := HexBoardAux.reach_list hp
    exact Or.inr ⟨l, hl, hc, hhead, by rw [hlast]; simpa using hend, hchain⟩

end AhlbergHoffman.Strict.Improvement
