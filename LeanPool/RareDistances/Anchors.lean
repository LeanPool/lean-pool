/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.AnchorsAux6

/-!
Lemma 3.2 (Sparse anchors).
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical in
/-- **Lemma 3.2.** Fix `K`, `c > 0` and `B`. If `A` is large and has at most `K` rare
distances, there do not exist `s > 0` and a chain `x 0, …, x (m - 1)` of `m ≥ c · #A`
points of `A` such that each `x i` is at distance `s` from some point of `A`, and each
sub-chain of length at most `s` has at most `B` points. -/
theorem sparse_anchors (K : ℕ) {c : ℝ} (hc : 0 < c) (B : ℕ) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (m : ℕ) (x : ℕ → ℂ) (s : ℝ), 0 < s → IsChain m x → (∀ i < m, x i ∈ A) →
        c * #A ≤ m → (∀ i < m, ∃ y ∈ A, dist (x i) y = s) →
        (∀ i j, i ≤ j → j < m → chainLength x i j ≤ s → j - i + 1 ≤ B) → False :=
  AnchorsAux.sparse_anchors K hc B

end RareDistances
