/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences
public import LeanPool.BurnsideX.Proof.Turns.LargeOccurrence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The paper's greedy cost at threshold seventy-eight

The cost sums actual fractional measures over the proved finite family of
long maximal occurrences with their unique aligned roots. It is extended by
zero outside the range n ≥ 16 and r > 0 used by the paper.
-/

@[expose] public section

namespace BurnsideX.Proof

/-- A boundary residual is charged only when it is too short for an old credit. -/
theorem boundary_residual_charge (residual : ℕ) {period bound : ℕ}
    (hperiod : 0 < period) (hbound : 0 < bound) (credited : Prop) [Decidable credited]
    (hshort : ¬credited → residual < bound * period) :
    let measure : ℚ := (residual : ℚ) / period
    (if credited then 0 else measure) < (bound : ℚ) ∧
      (if credited then 0 else measure) ≤ measure := by
  by_cases h : credited
  · simpa only [ite_eq_left h] using And.intro (Nat.cast_pos'.mpr hbound : (0 : ℚ) < bound)
      (div_nonneg (Nat.cast_nonneg' residual) (Nat.cast_nonneg' period) :
        (0 : ℚ) ≤ (residual : ℚ) / period)
  · have hlt : (residual : ℚ) / period < bound := by
      apply (div_lt_iff₀ (Nat.cast_pos'.mpr hperiod)).mpr
      exact_mod_cast hshort h
    simpa only [ite_eq_right h] using And.intro hlt (le_refl ((residual : ℚ) / period))

open ART -- Pinned upstream proof declarations

/-- The sum of actual fractional measures of maximal rank-r occurrences
with measure at least 78. Outside n ≥ 16 and r > 0 it is extended by zero. -/
noncomputable def rankOccurrenceCost {m : ℕ} (n r : ℕ) (A : FreeGroup (Fin m)) : ℚ := by
  classical
  exact if h : 16 ≤ n ∧ 0 < r then
    ∑ p ∈ (finite_maximal_rank_occurrences_at_least n r h.1 h.2 A 78 (by norm_num)).toFinset,
      (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ)
  else 0

/-- The literal finite-sum meaning of the cost. The family
records positions and the unique long aligned root; repetition counts remain
existential. Its finiteness is proved independently of the cost. -/
theorem rankOccurrenceCost_eq_sum {m : ℕ} (n r : ℕ) (hn : 16 ≤ n) (hr : 0 < r)
    (A : FreeGroup (Fin m)) :
    rankOccurrenceCost n r A =
      ∑ p ∈ (finite_maximal_rank_occurrences_at_least n r hn hr A 78 (by norm_num)).toFinset,
        (p.1.2.1.length : ℚ) / (p.2.toWord.length : ℚ) := by
  classical
  unfold rankOccurrenceCost
  exact dite_eq_left ⟨hn, hr⟩

/-- The greedy cost is nonnegative, independently of any progress argument. -/
theorem rankOccurrenceCost_nonneg {m : ℕ} (n r : ℕ) (hn : 16 ≤ n) (hr : 0 < r)
    (A : FreeGroup (Fin m)) : 0 ≤ rankOccurrenceCost n r A := by
  rw [rankOccurrenceCost_eq_sum n r hn hr A]
  exact Finset.sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end BurnsideX.Proof
