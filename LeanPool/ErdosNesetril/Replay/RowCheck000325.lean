/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices

/-! Recover entrywise correctness from a finite row of Boolean checks. -/

@[expose] public section
namespace EN.Certificate.RowCheck000325

/-- A verified row of Boolean checks supplies a proof at each original column. -/
theorem sound {n : ℕ} (test : Fin n → Bool)
    (h : (List.finRange n).all test = true) : ∀ j, test j = true := by
  intro j
  exact List.all_eq_true.mp h j (by simp)

end EN.Certificate.RowCheck000325
