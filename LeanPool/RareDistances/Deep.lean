/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.DeepAuxMain

/-!
Lemma 4.4 (Deep vertices).
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical in
/-- **Lemma 4.4.** Fix `K`, `j` and `ε > 0`. If `A` is large and has at most `K` rare
distances then, for each top-`j` length `d`, at most `ε · #A` vertices of the 2-core of
the distance-`d` graph lie outside `B_2` and have degree more than `36` in the core. -/
theorem deep_vertices (K j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K → ∀ d ∈ topSet A j,
      (#((core A d).filter fun v => v ∉ outer A 2 ∧ 36 < coreDeg A d v) : ℝ) ≤ ε * #A :=
  DeepAux.deep_vertices K j hε

end RareDistances
