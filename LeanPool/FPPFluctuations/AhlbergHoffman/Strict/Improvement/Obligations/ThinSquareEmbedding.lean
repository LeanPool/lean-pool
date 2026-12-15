/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Interval
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinSquareEmbeddingAux

/-!
# Embedding groups of sites into assigned squares

Source: Part V, Section 6.2 ("In another copy of `Λ`, for each rectangle take a `b`-by-`b` square of
sites with lower corner at
the lattice offset plus `4Sb(i+j, i+2j)`. Distinct corners differ by at least `4Sb` in some
coordinate since the displayed
integer map is one-to-one. If the indices increase weakly and change, every site in the next square
lies at least `2S`
ahead in both coordinates of every site in the preceding square. Fix, for each input rectangle, an
injection of its sites
into its assigned square, for example by taking both finite lists in lexicographic order. … The
squares are disjoint.").
Deterministic, in index units (a site `k ∈ ℤ²` is at `c + S k`, so a displacement of `2S` is an
index increment of `2`).
The rectangle `idx = (i, j)` is assigned the square `4b (i + j, i + 2j) + [0, b)²` of target sites.
For pairwise disjoint finite groups
`G idx` of at most `b²` sites there is a map `e` that is injective on `⋃ G idx`, sends each group
into its square, increases every
coordinate by at least `2` from any site of a group to any site of a weakly larger distinct group,
and keeps the images of the
groups with `|i| ≤ I`, `|j| ≤ J` in `[-b(4(I+2J)+1), b(4(I+2J)+1)]²`.
Used by `thin_square_comparison`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement

/-- Injection of the groups into their assigned squares with the chain property (Part V, Section
6.2).
-/
theorem thin_square_embedding (b : ℕ) (hb : 1 ≤ b) (G : ℤ × ℤ → Set (ℤ × ℤ))
    (hG : Pairwise fun idx idx' => Disjoint (G idx) (G idx'))
    (hfin : ∀ idx, (G idx).Finite ∧ (G idx).ncard ≤ b ^ 2) :
    ∃ e : ℤ × ℤ → ℤ × ℤ,
      Set.InjOn e (⋃ idx, G idx) ∧
      (∀ idx, ∀ k ∈ G idx,
        4 * (b : ℤ) * (idx.1 + idx.2) ≤ (e k).1 ∧ (e k).1 < 4 * (b : ℤ) * (idx.1 + idx.2) + b ∧
        4 * (b : ℤ) * (idx.1 + 2 * idx.2) ≤ (e k).2 ∧ (e k).2 < 4 * (b : ℤ) * (idx.1 + 2 * idx.2) +
          b) ∧
      (∀ idx idx', idx ≠ idx' → idx.1 ≤ idx'.1 → idx.2 ≤ idx'.2 →
        ∀ k ∈ G idx, ∀ k' ∈ G idx', 2 ≤ (e k').1 - (e k).1 ∧ 2 ≤ (e k').2 - (e k).2) ∧
      (∀ I J : ℕ, ∀ idx, |idx.1| ≤ (I : ℤ) → |idx.2| ≤ (J : ℤ) → ∀ k ∈ G idx,
        |(e k).1| ≤ (b : ℤ) * (4 * ((I : ℤ) + 2 * J) + 1) ∧ |(e k).2| ≤ (b : ℤ) * (4 * ((I : ℤ) + 2
          * J) + 1)) := by
  exact ThinSquareEmbeddingAux.embedding b hb G hG hfin

end AhlbergHoffman.Strict.Improvement
