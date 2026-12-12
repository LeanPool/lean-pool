/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.CircleAuxMain

/-!
Lemma 3.1 (No heavy circle).
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical in
/-- **Lemma 3.1.** For fixed `K` and `c > 0`, if `A` is large and has at most `K` rare
distances, then no circle contains `c · #A` points of `A`. -/
theorem no_heavy_circle (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (z : ℂ) (ρ : ℝ), (#(A.filter fun p => dist p z = ρ) : ℝ) < c * #A :=
  CircleAux.no_heavy_circle K hc

end RareDistances
