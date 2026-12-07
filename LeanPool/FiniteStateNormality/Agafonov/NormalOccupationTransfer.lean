/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedOccupationTypicality
public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence

/-! Transfer uniformly typical finite-word rewards to every weighted-normal input. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators
open Filter Topology
namespace Selector
variable {b : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem abs_pathReward_le (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (K : ℝ) (hK : ∀ q a, |F q a| ≤ K) (q : Q) (w : List (Fin b)) :
    |M.pathReward F q w| ≤ (w.length : ℝ) * K := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rw [pathReward_cons]
    calc
      _ ≤ |F q a| + |M.pathReward F (M.step q a) w| := abs_add_le _ _
      _ ≤ K + (w.length : ℝ) * K := add_le_add (hK q a) (ih _)
      _ = _ := by simp [Nat.cast_add]; ring

omit [Fintype Q] [DecidableEq Q] in
theorem abs_pathReward_centered_le (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (m K : ℝ) (hK : ∀ q a, |F q a - m| ≤ K) (q : Q) (w : List (Fin b)) :
    |M.pathReward F q w - (w.length : ℝ) * m| ≤ (w.length : ℝ) * K := by
  simpa only [M.pathReward_sub, M.pathReward_const] using
    M.abs_pathReward_le (fun q a => F q a - m) K hK q w

omit [DecidableEq Q] in
/-- Aligned input blocks have exact additive rewards, with their actual starting states. -/
theorem abs_pathReward_blocks_le (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (m : ℝ) (x : ℕ → Fin b) (t n : ℕ) (q : Q) :
    |M.pathReward F q (prefixList x (n * t)) - (n * t : ℕ) * m| ≤
      ∑ i ∈ Finset.range n,
        M.uniformPathDiscrepancy F m (prefixList (fun j => x (i * t + j)) t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, prefix_add, M.pathReward_append, Nat.cast_add, add_mul,
      Finset.sum_range_succ]
    calc
      _ = |(M.pathReward F q (prefixList x (n * t)) - (n * t : ℕ) * m) +
          (M.pathReward F (M.run q (prefixList x (n * t)))
            (prefixList (fun j => x (n * t + j)) t) - (t : ℝ) * m)| := by congr 1; ring
      _ ≤ |M.pathReward F q (prefixList x (n * t)) - (n * t : ℕ) * m| +
          |M.pathReward F (M.run q (prefixList x (n * t)))
            (prefixList (fun j => x (n * t + j)) t) - (t : ℝ) * m| := abs_add_le _ _
      _ ≤ _ := add_le_add ih (by
        simpa only [prefix_length] using
          (M.abs_pathReward_le_uniformPathDiscrepancy F m
            (prefixList (fun j => x (n * t + j)) t) (M.run q (prefixList x (n * t)))))

omit [DecidableEq Q] in
/-- The unfinished final block contributes at most `K*t`. -/
theorem abs_pathReward_prefix_le (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (m K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ q a, |F q a - m| ≤ K)
    (x : ℕ → Fin b) (t : ℕ) (ht : 0 < t) (n : ℕ) (q : Q) :
    |M.pathReward F q (prefixList x n) - (n : ℝ) * m| ≤
      (∑ i ∈ Finset.range (n / t),
        M.uniformPathDiscrepancy F m (prefixList (fun j => x (i * t + j)) t)) + K * t := by
  have hn : n = (n / t) * t + n % t := by simpa [Nat.mul_comm] using (Nat.div_add_mod n t).symm
  nth_rw 1 [hn]
  rw [prefix_add, M.pathReward_append]
  have hnr : (n : ℝ) = ((n / t) * t : ℕ) + (n % t : ℕ) := by exact_mod_cast hn
  rw [hnr, add_mul]
  calc
    _ = |(M.pathReward F q (prefixList x ((n / t) * t)) - ((n / t) * t : ℕ) * m) +
        (M.pathReward F (M.run q (prefixList x ((n / t) * t)))
          (prefixList (fun j => x ((n / t) * t + j)) (n % t)) - (n % t : ℕ) * m)| := by
      congr 1
      ring
    _ ≤ |M.pathReward F q (prefixList x ((n / t) * t)) - ((n / t) * t : ℕ) * m| +
        |M.pathReward F (M.run q (prefixList x ((n / t) * t)))
          (prefixList (fun j => x ((n / t) * t + j)) (n % t)) - (n % t : ℕ) * m| := abs_add_le _ _
    _ ≤ _ := add_le_add (M.abs_pathReward_blocks_le F m x t (n / t) q) (by
      have h := M.abs_pathReward_centered_le F m K hK
        (M.run q (prefixList x ((n / t) * t)))
        (prefixList (fun j => x ((n / t) * t + j)) (n % t))
      simp only [prefix_length] at h
      apply h.trans
      have hmod : ((n % t : ℕ) : ℝ) ≤ t := by exact_mod_cast (Nat.mod_lt n ht).le
      nlinarith)

omit [DecidableEq Q] in
/-- The finite-word-to-every-normal transfer. The approximation premise is supplied
by the proved finite Markov second-moment theorem in the public endpoint below. -/
theorem normal_pathReward_tendsto_of_approximation (M : Selector (Fin b) Q)
    (α : LetterDistribution b) {x : ℕ → Fin b} (hx : IsWeightedNormal α x)
    (F : Q → Fin b → ℝ) (m : ℝ)
    (happrox : Tendsto (fun n : ℕ =>
      (∑ w : Fin n → Fin b, α.wordMass (List.ofFn w) *
        M.uniformPathDiscrepancy F m (List.ofFn w)) / n) atTop (𝓝 0)) (q : Q) :
    Tendsto (fun n : ℕ => M.pathReward F q (prefixList x n) / n) atTop (𝓝 m) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (happrox.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  let t := max T 1
  have ht : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let E := ∑ w : Fin t → Fin b, α.wordMass (List.ofFn w) *
    M.uniformPathDiscrepancy F m (List.ofFn w)
  have hE : E / t < ε / 2 := hT t (le_max_left _ _)
  let S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k,
    M.uniformPathDiscrepancy F m (prefixList (fun j => x (i * t + j)) t)
  have hlim : Tendsto (fun k : ℕ => S k / k) atTop (𝓝 E) :=
    hx.isWeightedBlockingNormal.windowAverage_tendsto t ht (M.uniformPathDiscrepancy F m)
  have hprod := (hlim.comp (Nat.tendsto_div_const_atTop (Nat.ne_of_gt ht))).mul
    (nat_div_frequency_tendsto ht)
  have hsub : Tendsto (fun n : ℕ => S (n / t) / n) atTop (𝓝 (E / t)) := by
    have hprod' : Tendsto
        (fun n : ℕ => S (n / t) / (n / t : ℕ) * ((n / t : ℕ) : ℝ) / n)
        atTop (𝓝 (E / t)) := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_assoc] using hprod
    apply hprod'.congr'
    filter_upwards [eventually_ge_atTop t] with n hn
    have hqR : ((n / t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.div_pos hn ht)
    simp [hqR]
  let K := ∑ q, ∑ a, |F q a - m|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => abs_nonneg _
  have hK : ∀ q a, |F q a - m| ≤ K := by
    intro q a
    calc
      _ ≤ ∑ a, |F q a - m| := Finset.single_le_sum (fun a _ => abs_nonneg _) (Finset.mem_univ a)
      _ ≤ K := Finset.single_le_sum
        (s := Finset.univ) (f := fun s : Q => ∑ a, |F s a - m|)
        (fun s _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ q)
  have hupper := hsub.add (tendsto_const_div_atTop_nhds_zero_nat (K * t))
  simp only [add_zero] at hupper
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hupper.eventually (gt_mem_nhds (by linarith : E / t < ε)))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq]
  have heq : M.pathReward F q (prefixList x n) / n - m =
      (M.pathReward F q (prefixList x n) - (n : ℝ) * m) / n := by field_simp
  rw [heq, abs_div, abs_of_pos hnR]
  calc
    _ ≤ (S (n / t) + K * t) / n :=
      div_le_div_of_nonneg_right (M.abs_pathReward_prefix_le F m K hK0 hK x t ht n q) hnR.le
    _ = S (n / t) / n + (K * t) / n := add_div _ _ _
    _ < ε := hN n (le_trans (le_max_left _ _) hn)

/-- Every α-normal input has the stationary mean of every finite state-letter observable.
The stationary law and finite-word concentration are proved elsewhere, not hidden assumptions. -/
theorem normal_pathReward_tendsto (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r)
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary (M.transitionMatrix α) π)
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (F : Q → Fin b → ℝ) (q : Q) :
    Tendsto (fun n : ℕ => M.pathReward F q (prefixList x n) / n)
      atTop (𝓝 (stationaryRewardMean α π F)) :=
  M.normal_pathReward_tendsto_of_approximation α hx F _
    (M.uniformPathDiscrepancy_mean_tendsto_zero α hα hM hπ F) q

end Selector
end Agafonov
