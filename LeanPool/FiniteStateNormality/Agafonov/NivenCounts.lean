/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality

/-! Exact zero-based count conventions for the weighted Niven equivalence. -/

@[expose] public section


namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- Occurrence indicator at one starting position. -/
def blockIndicator {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (i : ℕ) : ℕ :=
  if prefixList (fun j => x (i + j)) w.length == w then 1 else 0

/-- Counts sampled starts `s, s+d, ..., s+(n-1)d`. -/
def stepBlockCount {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (d s n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, blockIndicator x w (s + i * d)

/-- Counts starts less than `n` in one residue class modulo the word length. -/
def residueBlockCount {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (s n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if i % w.length = s then blockIndicator x w i else 0

/-- Aligned nonoverlapping occurrences, normalized by number of sampled blocks. -/
def IsWeightedBlockingNormal {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) : Prop :=
  ∀ w : List (Fin b), 0 < w.length →
    Tendsto (fun n : ℕ => (stepBlockCount x w w.length 0 n : ℝ) / n)
      atTop (𝓝 (α.wordMass w))

/-- Borel's all-residue convention, normalized by input length. -/
def IsWeightedBorelNormal {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) : Prop :=
  ∀ w : List (Fin b), 0 < w.length → ∀ s : ℕ, s < w.length →
    Tendsto (fun n : ℕ => (residueBlockCount x w s n : ℝ) / n)
      atTop (𝓝 (α.wordMass w / w.length))

theorem blockCount_eq_sum {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) :
    blockCount x w n = ∑ i ∈ Finset.range n, blockIndicator x w i := by
  induction n with
  | zero => simp [blockCount]
  | succ n ih =>
    simp only [blockCount, List.range_succ, List.countP_append, List.countP_singleton,
      Finset.sum_range_succ, blockIndicator] at *
    rw [ih]

/-- Observation 7.1: residue counts partition every possible start exactly. -/
theorem sum_residueBlockCount {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (hw : 0 < w.length) (n : ℕ) :
    (∑ s ∈ Finset.range w.length, residueBlockCount x w s n) = blockCount x w n := by
  rw [blockCount_eq_sum]
  simp only [residueBlockCount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Nat.mod_lt i hw]

/-- Group a consecutive interval into blocks, with no counting approximation. -/
theorem sum_range_mul_eq_blocks (f : ℕ → ℕ) (n k : ℕ) :
    (∑ i ∈ Finset.range (n * k), f i) =
      ∑ j ∈ Finset.range n, ∑ s ∈ Finset.range k, f (j * k + s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- At a multiple-of-length cutoff, a residue count is exactly a sampled-block count. -/
theorem residueBlockCount_mul {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    {s : ℕ} (hs : s < w.length) (n : ℕ) :
    residueBlockCount x w s (n * w.length) = stepBlockCount x w w.length s n := by
  rw [residueBlockCount, sum_range_mul_eq_blocks]
  apply Finset.sum_congr rfl
  intro j hj
  have hmod (r : ℕ) (hr : r ∈ Finset.range w.length) :
      (j * w.length + r) % w.length = r := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
  calc
    (∑ r ∈ Finset.range w.length,
      if (j * w.length + r) % w.length = s then blockIndicator x w (j * w.length + r) else 0) =
        ∑ r ∈ Finset.range w.length,
          if r = s then blockIndicator x w (j * w.length + r) else 0 := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [hmod r hr]
    _ = blockIndicator x w (s + j * w.length) := by simp [hs, Nat.add_comm]

@[simp] theorem blockCount_nil {b : ℕ} (x : ℕ → Fin b) (n : ℕ) :
    blockCount x [] n = n := by simp [blockCount]

/-- Empty-word sliding normality is automatic, independent of the stream and weights. -/
theorem weighted_empty_frequency {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    Tendsto (fun n : ℕ => (blockCount x [] n : ℝ) / n) atTop (𝓝 (α.wordMass [])) := by
  apply tendsto_congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩) |>.mpr tendsto_const_nhds
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [hn0]

/-- The immediate direction of the three-way equivalence, including the empty word. -/
theorem IsWeightedBorelNormal.isWeightedNormal {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedBorelNormal α x) : IsWeightedNormal α x := by
  intro w
  by_cases hw : 0 < w.length
  · have h := tendsto_finsetSum (Finset.range w.length) (fun s hs =>
      hx w hw s (Finset.mem_range.mp hs))
    have hk : (w.length : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hw
    have hsum (n : ℕ) :
        (∑ s ∈ Finset.range w.length, (residueBlockCount x w s n : ℝ) / n) =
          (blockCount x w n : ℝ) / n := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_residueBlockCount x w hw n]
    simpa only [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hk] using h
  · have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact weighted_empty_frequency α x

/-- Borel's all-phase statement gives aligned blocks with the Section 2 normalization. -/
theorem IsWeightedBorelNormal.isWeightedBlockingNormal {b : ℕ}
    {α : LetterDistribution b} {x : ℕ → Fin b} (hx : IsWeightedBorelNormal α x) :
    IsWeightedBlockingNormal α x := by
  intro w hw
  have h := (hx w hw 0 hw).comp (tendsto_atTop_mono (fun n =>
    Nat.le_mul_of_pos_right n hw) tendsto_id)
  have h' := h.mul_const (w.length : ℝ)
  have hk : (w.length : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hw
  convert h' using 1
  · funext n
    simp only [Function.comp_apply, residueBlockCount_mul x w hw, Nat.cast_mul]
    field_simp
  · field_simp

end Agafonov
