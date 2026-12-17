/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Parameters

/-!
# Slot trees and the additive configuration gap in bin packing

Main result (Theorem 1). The explicit number binCount n is attained as the
integer optimum of an n-item instance. Its BP and CS fractional optima
are both n/3. All sufficiently large n occur, with no restriction modulo 3.
-/

@[expose] public section

namespace SlotTree
open Real Filter Topology
noncomputable section

/-- A slowly growing choice of the number of ranks per label. -/
def groupSize (n : ℕ) := ⌊√(√(log (log n)) / 10)⌋₊

/-- The explicit b(n) for Theorem 1. Realizability is only claimed
    for sufficiently large n. -/
def binCount (n : ℕ) : ℕ := binCountFor n (groupSize n)

theorem groupSize_limit : Tendsto groupSize atTop atTop := by
  have hn : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => log (log n)) atTop atTop := tendsto_log_atTop.comp hn
  exact tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp
    ((tendsto_sqrt_atTop.comp hd).atTop_div_const (by norm_num : (0 : ℝ) < 10)))

theorem groupSize_bound (n : ℕ) :
    10 * (groupSize n : ℝ) ^ 2 ≤ √(log (log n)) := by
  have h : (groupSize n : ℝ) ≤ √(√(log (log n)) / 10) :=
    Nat.floor_le (sqrt_nonneg _)
  have := (Real.le_sqrt (by positivity) (by positivity)).mp h
  linarith

/-- Both conclusions of Theorem 1 for the specific function binCount. -/
theorem main_at :
    (∀ᶠ n in atTop, RealizesAt n (binCount n) (denominator n ((n - 3) / 3))) ∧
      Tendsto (fun n => ((binCount n : ℝ) - (n : ℝ) / 3) / F n) atTop (𝓝 (1 / 4)) := by
  have hn : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => log (log n)) atTop atTop := tendsto_log_atTop.comp hn
  have hb : ∀ᶠ n in atTop, RealizesAt n (binCount n) (denominator n ((n - 3) / 3)) ∧
      |((binCount n : ℝ) - (n : ℝ) / 3) / F n - 1 / 4| ≤ 1 / (groupSize n : ℝ) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hd.eventually (eventually_gt_atTop 0), groupSize_limit.eventually
      (eventually_ge_atTop 2)] with n h d t
    exact estimate_at n _ h d t (groupSize_bound n)
  refine ⟨hb.mono (fun _ h => h.1), ?_⟩
  have tg : Tendsto (fun n => (groupSize n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp groupSize_limit
  have tz : Tendsto (fun n => 1 / (groupSize n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tg.inv_tendsto_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hb, tz.eventually (gt_mem_nhds he)] with n ho hu
  rw [Real.dist_eq]
  exact ho.2.trans_lt hu

theorem main_explicit :
    (∀ᶠ n in atTop, Realizes n (binCount n)) ∧
      Tendsto (fun n => ((binCount n : ℝ) - (n : ℝ) / 3) / F n) atTop (𝓝 (1 / 4)) :=
  ⟨main_at.1.mono fun _ h => h.forget, main_at.2⟩

/-- Theorem 1, with the witness supplied by the formula above. -/
theorem main :
    ∃ b : ℕ → ℕ, (∀ᶠ n in atTop, Realizes n (b n)) ∧
      Tendsto (fun n => ((b n : ℝ) - (n : ℝ) / 3) / F n) atTop (𝓝 (1 / 4)) :=
  ⟨binCount, main_explicit⟩

end
end SlotTree
