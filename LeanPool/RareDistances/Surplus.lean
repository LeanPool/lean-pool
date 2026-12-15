/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.SurplusAux

/-!
Lemma 4.2 (Surplus).
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical in
/-- The constant `α = 1 / (6 (K + 1)² + 6)` of Lemma 4.2. -/
noncomputable def surplusConst (K : ℕ) : ℝ := 1 / (6 * ((K : ℝ) + 1) ^ 2 + 6)

open scoped Classical in
theorem surplusConst_pos (K : ℕ) : 0 < surplusConst K := by
  unfold surplusConst
  positivity

open scoped Classical in
theorem surplusConst_le_one (K : ℕ) : surplusConst K ≤ 1 := by
  unfold surplusConst
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg ((K : ℝ) + 1)]

open scoped Classical in
/-- **Lemma 4.2, first part.** Fix `K`, `j` and `ε > 0`. If `A` is large and has at most
`K` rare distances, then `#(A \ B_j) ≥ (α - ε) · #A`. -/
theorem surplus_rest (K j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      (surplusConst K - ε) * #A ≤ #(rest A j) :=
  SurplusAux.surplus_rest K j hε

open scoped Classical in
/-- **Lemma 4.2, second part.** In the same setting, if a top-`j` length `d` is rich, the
2-core `H` of its graph satisfies `e(H) - #V(H) ≥ (α - ε) · #A`. -/
theorem surplus_core (K j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K → ∀ d ∈ topSet A j, IsRich A d →
      (surplusConst K - ε) * #A ≤ (#(pairsAt (core A d) d) : ℝ) / 2 - #(core A d) := by
  obtain ⟨n₀, hn₀⟩ := surplus_rest K j hε
  refine ⟨n₀, fun A hA hK d hd hrich => ?_⟩
  have hrest := hn₀ A hA hK
  -- all pairs at distance `d` lie within `B_j`
  have hsub : pairsAt A d ⊆ pairsAt (outer A j) d := by
    intro e he
    have he' := mem_pairsAt.1 he
    have hr : rank A (dist e.1 e.2) < j := by
      rw [he'.2.2.2]
      exact (mem_topSet.1 hd).2
    exact mem_pairsAt.2 ⟨mem_outer_of_rank_lt he'.1 he'.2.1 hr,
      mem_outer_of_rank_lt he'.2.1 he'.1 (by rwa [dist_comm]), he'.2.2⟩
  have h1 := card_le_card hsub
  -- deleting vertices of degree at most one does not decrease edges minus vertices
  have h2 := card_pairsAt_add_le A d (outer A j) (outer_subset A j)
  have h3 : #(outer A j) + #(rest A j) = #A := by
    unfold outer
    exact card_sdiff_add_card_eq_card (rest_subset A j)
  have h4 : 2 * #A < #(pairsAt A d) := hrich
  have h5 : 2 * #(rest A j) + 2 * #(core A d) < #(pairsAt (core A d) d) := by omega
  have h6 : 2 * (#(rest A j) : ℝ) + 2 * #(core A d) < #(pairsAt (core A d) d) := by
    exact_mod_cast h5
  linarith

end RareDistances
