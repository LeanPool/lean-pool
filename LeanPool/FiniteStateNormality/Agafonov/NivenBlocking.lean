/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenWindowCounting

/-!
# Niven Blocking
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- Counts every wholly contained start in a finite word. -/
def finiteSlidingCount {b : ℕ} (w u : List (Fin b)) : ℕ :=
  ∑ i ∈ Finset.range (u.length - (w.length - 1)), finiteBlockIndicator w u i

/-- The product expectation of the within-block sliding count is exact. -/
theorem LetterDistribution.expect_finiteSlidingCount {b : ℕ} (α : LetterDistribution b)
    (w : List (Fin b)) (hw : 0 < w.length) (t : ℕ) :
    (∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) * (finiteSlidingCount w (List.ofFn u) : ℝ)) =
      (t - (w.length - 1) : ℕ) * α.wordMass w := by
  simp only [finiteSlidingCount, List.length_ofFn, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i ∈ Finset.range (t - (w.length - 1)), α.wordMass w := by
      apply Finset.sum_congr rfl
      intro i hi
      exact α.expect_finiteBlockIndicator w i (by have := Finset.mem_range.mp hi; omega)
    _ = _ := by simp

@[simp] theorem stepBlockCount_succ {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (d s n : ℕ) :
    stepBlockCount x w d s (n + 1) = stepBlockCount x w d s n + blockIndicator x w (s + n * d) := by
  simp only [stepBlockCount, Finset.sum_range_succ]

/-- Reindex a finite sampled-window average by its observed word. -/
theorem sampledWindowSum_eq_counts {b : ℕ} (x : ℕ → Fin b) (d s k n : ℕ)
    (F : List (Fin b) → ℝ) :
    (∑ i ∈ Finset.range n, F (prefixList (fun j => x (s + i * d + j)) k)) =
      ∑ w : Fin k → Fin b, (stepBlockCount x (List.ofFn w) d s n : ℝ) * F (List.ofFn w) := by
  classical
  induction n with
  | zero => simp [stepBlockCount]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp_rw [stepBlockCount_succ, Nat.cast_add, add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    simp [blockIndicator, prefixList]

/-- Blocking normality evaluates observables on aligned length-t blocks. -/
theorem IsWeightedBlockingNormal.windowAverage_tendsto {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedBlockingNormal α x) (t : ℕ) (ht : 0 < t)
    (F : List (Fin b) → ℝ) :
    Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, F (prefixList (fun j => x (i * t + j)) t)) / n)
      atTop (𝓝 (∑ w : Fin t → Fin b, α.wordMass (List.ofFn w) * F (List.ofFn w))) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin t → Fin b))
    (fun w _ => Filter.Tendsto.mul_const (F (List.ofFn w))
      (hx (List.ofFn w) (by simpa using ht)))
  simp only [List.length_ofFn] at h
  convert h using 1
  funext n
  have he := sampledWindowSum_eq_counts x t 0 t n F
  simp only [Nat.zero_add] at he
  rw [he]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- No crossing-boundary occurrences are counted in the sum of within-block counts. -/
theorem sum_aligned_finiteSlidingCount_le {b : ℕ} (x : ℕ → Fin b)
    (w : List (Fin b)) (hw : 0 < w.length) (t n : ℕ) :
    (∑ i ∈ Finset.range n, finiteSlidingCount w (prefixList (fun j => x (i * t + j)) t)) ≤
      blockCount x w (n * t) := by
  rw [blockCount_eq_sum, sum_range_mul_eq_blocks]
  apply Finset.sum_le_sum
  intro i hi
  unfold finiteSlidingCount
  simp only [prefix_length]
  calc
    _ = ∑ j ∈ Finset.range (t - (w.length - 1)), blockIndicator x w (i * t + j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [finiteBlockIndicator_prefix _ w t j (by have := Finset.mem_range.mp hj; omega)]
      simp only [blockIndicator, Nat.add_assoc]
    _ ≤ ∑ j ∈ Finset.range t, blockIndicator x w (i * t + j) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le _ _))

/-- A fixed aligned-block observable yields an asymptotic sliding lower bound. -/
theorem IsWeightedBlockingNormal.sliding_lower_at_length {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedBlockingNormal α x) (w : List (Fin b))
    (hw : 0 < w.length) (t : ℕ) (ht : 0 < t) (c : ℝ)
    (hc : c < ((t - (w.length - 1) : ℕ) : ℝ) * α.wordMass w / t) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c < (blockCount x w n : ℝ) / n := by
  let S : ℕ → ℝ := fun m =>
    ∑ i ∈ Finset.range m, (finiteSlidingCount w (prefixList (fun j => x (i * t + j)) t) : ℝ)
  have hlim : Tendsto (fun m : ℕ => S m / m) atTop
      (𝓝 (((t - (w.length - 1) : ℕ) : ℝ) * α.wordMass w)) := by
    simpa only [S, α.expect_finiteSlidingCount w hw t] using
      hx.windowAverage_tendsto t ht (fun u => (finiteSlidingCount w u : ℝ))
  have hprod := (hlim.comp (Nat.tendsto_div_const_atTop (Nat.ne_of_gt ht))).mul
    (nat_div_frequency_tendsto ht)
  have hsub : Tendsto (fun n : ℕ => S (n / t) / n) atTop
      (𝓝 ((((t - (w.length - 1) : ℕ) : ℝ) * α.wordMass w) / t)) := by
    have hprod' : Tendsto
        (fun n : ℕ => S (n / t) / (n / t : ℕ) * ((n / t : ℕ) : ℝ) / n) atTop
        (𝓝 ((((t - (w.length - 1) : ℕ) : ℝ) * α.wordMass w) / t)) := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_assoc] using hprod
    apply hprod'.congr'
    filter_upwards [eventually_ge_atTop t] with n hn
    have hqR : ((n / t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.div_pos hn ht)
    simp [hqR]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsub.eventually (lt_mem_nhds hc))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnR : 0 ≤ (n : ℝ) := by positivity
  have hcount := sum_aligned_finiteSlidingCount_le x w hw t (n / t)
  have hfull := (blockCount_gap x w (Nat.div_mul_le_self n t)).1
  have hle : S (n / t) ≤ (blockCount x w n : ℝ) := by
    dsimp [S]
    rw [← Nat.cast_sum]
    exact_mod_cast le_trans hcount hfull
  exact lt_of_lt_of_le (hN n (le_trans (le_max_left _ _) hn))
    (div_le_div_of_nonneg_right hle hnR)


/-- Letting the aligned block length grow removes its boundary loss. -/
theorem IsWeightedBlockingNormal.sliding_lower {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedBlockingNormal α x) (w : List (Fin b))
    (hw : 0 < w.length) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → α.wordMass w - ε < (blockCount x w n : ℝ) / n := by
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) * α.wordMass w / (m + (w.length - 1) : ℕ))
      atTop (𝓝 (α.wordMass w)) := by
    have h := (tendsto_natCast_div_add_atTop ((w.length - 1 : ℕ) : ℝ)).mul_const (α.wordMass w)
    simpa [Nat.cast_add, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  obtain ⟨M, hM⟩ :=
    eventually_atTop.mp (hlim.eventually (lt_mem_nhds (by linarith : α.wordMass w -
      ε < α.wordMass w)))
  let m := max M 1
  have hm : 1 ≤ m := le_max_right _ _
  apply hx.sliding_lower_at_length w hw (m + (w.length - 1)) (by omega) (α.wordMass w - ε)
  simpa only [Nat.add_sub_cancel] using hM m (le_max_left _ _)

/-- Aligned blocking normality implies sliding normality for every probability vector,
as in Huang and Mayordomo's Theorem 2.1. The proof uses exact product expectations
and boundary counts. -/
theorem IsWeightedBlockingNormal.isWeightedNormal {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedBlockingNormal α x) : IsWeightedNormal α x := by
  intro w
  by_cases hw : 0 < w.length
  · have htotal (n : ℕ) (hn : 1 ≤ n) :
        (∑ u : Fin w.length → Fin b, (blockCount x (List.ofFn u) n : ℝ) / n) =
          ∑ u : Fin w.length → Fin b, α.wordMass (List.ofFn u) := by
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_blockCount, α.sum_wordMass]
      simp [hnR]
    have h := finite_frequency_tendsto_of_weighted_lower
      (fun n (u : Fin w.length → Fin b) => (blockCount x (List.ofFn u) n : ℝ) / n)
      (fun u => α.wordMass (List.ofFn u)) htotal
      (fun u ε hε => hx.sliding_lower (List.ofFn u) (by simpa using hw) ε hε)
    simpa only [List.ofFn_get] using h w.get
  · have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact weighted_empty_frequency α x

end Agafonov
