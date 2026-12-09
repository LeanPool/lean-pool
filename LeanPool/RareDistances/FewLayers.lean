/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.FewAuxMain

/-!
Lemma 5.1 (Few layers).
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical in
/-- **Lemma 5.1.** There is an absolute constant `C₀` such that, for fixed `K`, `I`, `J`
and `ε > 0`, if `A` is large and has at most `K` rare distances, then at most
`(C₀ I² J^(2/3) + ε) · #A` unordered pairs of points of `B_I` are at a top-`J` distance.
(The left-hand side below counts ordered pairs, hence the factor `2`.) -/
theorem few_layers :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (K I J : ℕ) (ε : ℝ), 0 < ε →
      ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
        (#((outer A I).offDiag.filter fun e => dist e.1 e.2 ∈ topSet A J) : ℝ) ≤
          2 * (C₀ * (I : ℝ) ^ 2 * (J : ℝ) ^ ((2 : ℝ) / 3) + ε) * #A :=
  FewAux.few_layers

end RareDistances
