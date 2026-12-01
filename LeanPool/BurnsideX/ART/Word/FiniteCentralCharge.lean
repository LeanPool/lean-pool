/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat

/-! # Summing charges around a distinguished central index -/

@[expose] public section

namespace ART

theorem sum_lt_central_add_of_erased_sum_lt {α : Type*} [DecidableEq α]
    (s t : Finset α) (weight : α → ℚ) (central : α) (value extra : ℚ)
    (hsum : t.sum weight = s.sum weight) (hcentral : weight central = value)
    (hvalue : 0 ≤ value) (herase : (t.erase central).sum weight < extra) :
    s.sum weight < value + extra := by
  rw [← hsum]
  by_cases hmem : central ∈ t
  · rw [← Finset.add_sum_erase t weight hmem, hcentral]
    simpa only [add_comm] using add_lt_add_left herase value
  · rw [Finset.erase_eq_of_notMem hmem] at herase
    exact herase.trans_le (le_add_of_nonneg_left hvalue)
end ART
