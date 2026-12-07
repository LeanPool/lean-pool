/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectorCounting

/-!
# Selector-count extensions

The finite count lemmas in this file extend the compiled selector-counting
interface used in the proof of Kamae (1973), statement (4.9), pp. 142–147.
The underlying count is the existing `rangeOneCount`; no duplicate carrier is
introduced.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

noncomputable section

private theorem rangeOneCount_mono (τ : ℕ → ℕ) :
    Monotone (rangeOneCount τ) := by
  intro M N hMN
  classical
  unfold rangeOneCount
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 hMN, hk.2⟩

private theorem rangeOneCount_succ_eq (τ : ℕ → ℕ) (N : ℕ) :
    rangeOneCount τ (N + 1) =
      rangeOneCount τ N +
        (if rangeIndicator τ N = true then 1 else 0) := by
  classical
  unfold rangeOneCount
  rw [Finset.range_add_one]
  by_cases h : rangeIndicator τ N = true <;> simp [h, Finset.filter_insert]

private theorem rangeOneCount_succ_le (τ : ℕ → ℕ) (N : ℕ) :
    rangeOneCount τ (N + 1) ≤ rangeOneCount τ N + 1 := by
  rw [rangeOneCount_succ_eq τ N]
  by_cases h : rangeIndicator τ N = true <;> simp [h]

/-- Counting through the selected point `τ j` adds that point to the compiled
count below `τ j`; this is the successor cutoff identity used in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem rangeOneCount_succ_at_image
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j : ℕ) :
    rangeOneCount τ (τ j + 1) = j + 1 := by
  have hhit : rangeIndicator τ (τ j) = true :=
    (rangeIndicator_eq_true_iff τ (τ j)).2 ⟨j, rfl⟩
  calc
    rangeOneCount τ (τ j + 1) = rangeOneCount τ (τ j) + 1 := by
      rw [rangeOneCount_succ_eq τ (τ j), ite_eq_left hhit]
    _ = j + 1 := by
      rw [rangeIndicator_count_below hτ j]

/-- The number of selected positions below `N` is at most the number of all
positions below `N`, as used in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem rangeOneCount_le (τ : ℕ → ℕ) (N : ℕ) :
    rangeOneCount τ N ≤ N := by
  classical
  unfold rangeOneCount
  simpa using
    (Finset.card_filter_le (Finset.range N)
      (fun i => rangeIndicator τ i = true))

/-- Extending a physical cutoff by `q` introduces at most `q` additional
selected positions, the interval-count estimate used in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem rangeOneCount_interval_le (τ : ℕ → ℕ) (N q : ℕ) :
    rangeOneCount τ (N + q) - rangeOneCount τ N ≤ q := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hstep :
          rangeOneCount τ (N + (q + 1)) ≤
            rangeOneCount τ (N + q) + 1 := by
        simpa [Nat.add_assoc] using rangeOneCount_succ_le τ (N + q)
      omega

/-- For a strictly increasing selector, the number of selected positions below
`N` tends to infinity; this is the cofinal count fact used in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem rangeOneCount_tendsto_atTop
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    Filter.Tendsto (rangeOneCount τ) Filter.atTop Filter.atTop := by
  refine tendsto_atTop.2 ?_
  intro M
  filter_upwards [eventually_ge_atTop (τ M)] with N hN
  have hcount : rangeOneCount τ (τ M) ≤ rangeOneCount τ N :=
    rangeOneCount_mono τ hN
  rw [rangeIndicator_count_below hτ M] at hcount
  exact hcount

end

end Agafonov.Kamae1973
