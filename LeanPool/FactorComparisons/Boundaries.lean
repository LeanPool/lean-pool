/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Limits

/-!
# Exactness of the boundary count and a lower bound on the gap

Sharp transition to the boundary formula and a uniform extra term below it.
-/

@[expose] public section

namespace MarkerWindows

variable {p k R L m : ℕ}

theorem lower (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R)
    (l : k ^ L + 2 ≤ p) (h : m ∈ sizes p k) :
    baseline p k R + credit p k L ≤ m := by
  have e := (all_levels hp hk big L l).trans
    (Set.ncard_le_ncard (incl p k L) (residual_finite hk (by omega)))
  rw [← Nat.card_coe_set_eq] at e
  exact e.trans ((minimal hp hk).2 h)

theorem tight (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R) :
    IsLeast (sizes p k) (baseline p k R) ↔ p ≤ k + 1 := by
  constructor
  · intro h
    by_contra q
    have z := lower hp hk big (L:=1) (by rw [pow_one]; omega) h.1
    unfold credit at z
    split at z <;> omega
  intro q
  have e := minimal hp hk
  rwa [Nat.card_coe_set_eq, ← exhaustive q, base_card hp hk big] at e

end MarkerWindows
