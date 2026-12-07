/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenCounts

/-!
# Niven Boundary
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- An additive uniformly bounded error in the numerator does not change a frequency limit. -/
theorem frequency_tendsto_of_bounded_difference (f g : ℕ → ℝ) (C p : ℝ)
    (hbound : ∀ n, |f n - g n| ≤ C)
    (hg : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 p) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (ε / 2) hε2
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_div_atTop_nhds_zero_nat C) (ε / 2) hε2
  refine ⟨max (max N K) 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnK : K ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnR : 0 < (n : ℝ) :=
    by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
  have hfg : |f n / n - g n / n| ≤ C / n := by
    rw [← sub_div, abs_div, abs_of_pos hnR]
    exact div_le_div_of_nonneg_right (hbound n) (le_of_lt hnR)
  have hC : C / n < ε / 2 :=
    lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.dist_eq, sub_zero] using hK n hnK)
  have hgp : |g n / n - p| < ε / 2 := by simpa [Real.dist_eq] using hN n hnN
  rw [Real.dist_eq]
  calc
    |f n / n - p| ≤ |f n / n - g n / n| + |g n / n - p| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (f n / n - g n / n) (g n / n - p)
    _ < ε := by linarith

theorem frequency_tendsto_iff_bounded_difference (f g : ℕ → ℝ) (C p : ℝ)
    (hbound : ∀ n, |f n - g n| ≤ C) :
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 p) ↔
      Tendsto (fun n : ℕ => g n / n) atTop (𝓝 p) := by
  constructor
  · apply frequency_tendsto_of_bounded_difference g f C p
    intro n
    simpa [abs_sub_comm] using hbound n
  · exact frequency_tendsto_of_bounded_difference f g C p hbound

/-- Counts are monotone and grow by at most the number of new candidate starts. -/
theorem blockCount_gap {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    {m n : ℕ} (hmn : m ≤ n) :
    blockCount x w m ≤ blockCount x w n ∧ blockCount x w n ≤ blockCount x w m + (n - m) := by
  have he : n = m + (n - m) := by omega
  rw [he, blockCount_add]
  have h := blockCount_le (fun i => x (m + i)) w (n - m)
  constructor <;> omega

/-- Words wholly contained in the prefix; the empty word uses the existing n-start convention. -/
def containedBlockCount {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) : ℕ :=
  blockCount x w (n - (w.length - 1))

/-- The Section 8 prefix convention has a fixed boundary discrepancy of at most k−1. -/
theorem blockCount_contained_bound {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) :
    |(blockCount x w n : ℝ) - containedBlockCount x w n| ≤ (w.length - 1 : ℕ) := by
  obtain ⟨hl, hu⟩ := blockCount_gap x w (Nat.sub_le n (w.length - 1))
  have hu' : blockCount x w n ≤ blockCount x w (n - (w.length - 1)) + (w.length - 1) := by omega
  have hlR : (containedBlockCount x w n : ℝ) ≤ blockCount x w n := by exact_mod_cast hl
  have huR : (blockCount x w n : ℝ) ≤ containedBlockCount x w n + (w.length - 1 : ℕ) :=
    by exact_mod_cast hu'
  rw [abs_of_nonneg (sub_nonneg.mpr hlR)]
  linarith

/-- The existing sliding convention and the paper's contained-prefix convention are equivalent. -/
theorem isWeightedNormal_iff_contained {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ ∀ w : List (Fin b),
      Tendsto (fun n : ℕ => (containedBlockCount x w n : ℝ) / n)
        atTop (𝓝 (α.wordMass w)) := by
  unfold IsWeightedNormal
  apply forall_congr'
  intro w
  exact frequency_tendsto_iff_bounded_difference _ _ _ _ (blockCount_contained_bound x w)

/-- Deleting finitely many initial symbols changes every sliding count by a bounded amount. -/
theorem blockCount_shift_bound {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (s n : ℕ) :
    |(blockCount (fun i => x (s + i)) w n : ℝ) - blockCount x w n| ≤ (s : ℝ) := by
  have he := blockCount_add x w s n
  have he' := blockCount_add x w n s
  have hs := blockCount_le x w s
  have hs' := blockCount_le (fun i => x (n + i)) w s
  have hn : blockCount x w (s + n) = blockCount x w (n + s) := by rw [Nat.add_comm s n]
  have h₁ : blockCount (fun i => x (s + i)) w n ≤ blockCount x w n + s := by omega
  have h₂ : blockCount x w n ≤ blockCount (fun i => x (s + i)) w n + s := by omega
  have h₁R : (blockCount (fun i => x (s + i)) w n : ℝ) ≤ blockCount x w n + s :=
    by exact_mod_cast h₁
  have h₂R : (blockCount x w n : ℝ) ≤ blockCount (fun i => x (s + i)) w n + s :=
    by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

/-- Sliding weighted normality is invariant under an arbitrary finite shift. -/
theorem isWeightedNormal_shift_iff {b : ℕ} (α : LetterDistribution b)
    (x : ℕ → Fin b) (s : ℕ) :
    IsWeightedNormal α (fun i => x (s + i)) ↔ IsWeightedNormal α x := by
  unfold IsWeightedNormal
  apply forall_congr'
  intro w
  exact frequency_tendsto_iff_bounded_difference _ _ _ _ (blockCount_shift_bound x w s)

end Agafonov
