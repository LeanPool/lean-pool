/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Increasing cutoff selection

Cofinal finite tests yield an increasing diagonal of cutoffs, used in the
Lutz–Nandakumar–Pulari empirical entropy characterization.
-/

@[expose] public section



namespace Agafonov.Algthermo

/-- Select strictly increasing cutoffs that simultaneously pass the first
k+1 tests. No relation between the witnesses for consecutive stages is required. -/
theorem exists_increasing_cutoffs {Good : ℕ → ℕ → Prop}
    (h : ∀ k B, ∃ N, B ≤ N ∧ ∀ j ≤ k, Good j N) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∀ j k, j ≤ k → Good j (c k) := by
  classical
  let pick := fun k B => Classical.choose (h k B)
  have hpick (k B : ℕ) : B ≤ pick k B ∧ ∀ j ≤ k, Good j (pick k B) :=
    Classical.choose_spec (h k B)
  let c : ℕ → ℕ := Nat.rec (pick 0 1) fun k prev => pick (k + 1) (prev + 1)
  have hz : c 0 = pick 0 1 := rfl
  have hs (k : ℕ) : c (k + 1) = pick (k + 1) (c k + 1) := rfl
  refine ⟨c, strictMono_nat_of_lt_succ fun k => ?_, ?_⟩
  · rw [hs]
    exact (hpick (k + 1) (c k + 1)).1
  · intro j k hj
    cases k with
    | zero =>
        rw [hz]
        exact (hpick 0 1).2 j hj
    | succ k =>
        rw [hs]
        exact (hpick (k + 1) (c k + 1)).2 j hj


end Agafonov.Algthermo
