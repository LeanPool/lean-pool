/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Formula
public import LeanPool.FactorComparisons.ZeroTable
public import LeanPool.FactorComparisons.Counting
public import LeanPool.FactorComparisons.Small
public import LeanPool.FactorComparisons.TraceWords

/-!
# Combining zero and positive lengths

Reduce the exact count to the positive-length transfer identity.
-/

public section

namespace MarkerExact

theorem card_six {k s : ℕ} (hk : 2 ≤ k)
    (ver : 2 ≤ s →
      (Nat.card (Set.range (fun q : {q : FactorBound.Query // 0 < q.len} =>
        positiveWord k s q.val)) : ℤ) = positive (rowsFor k) (betaFor k) s) :
    6 * (Nat.card (Set.range (residual k s)) : ℤ) = sixTimes k s := by
  rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with rfl|rfl|hs
  · rw [residual_card_zero, sixTimes_zero]
    decide
  · rw [residual_card_one hk, sixTimes_one]
    decide
  have h₁ : 1 ≤ s := by omega
  have count := residual_count (s := s) hk (positiveWord k s) (pairHistory k s)
    (fun q r h => ((split hk h₁ q r).mp h).1)
    (fun _ _ hq hr => zero_iff hk h₁ hq hr)
    (fun _ _ hq hr => positiveWord_iff hk h₁ hq hr)
  rw [count, pairHistory_card hk h₁, Nat.cast_add, Nat.cast_pow, ver hs]
  exact all_systems hk hs

end MarkerExact
