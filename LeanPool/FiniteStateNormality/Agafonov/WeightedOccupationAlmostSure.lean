/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedStateFrequencies
public import LeanPool.FiniteStateNormality.Agafonov.BernoulliFiniteLaw
public import LeanPool.FiniteStateNormality.Agafonov.AlmostSureConcentration

/-!
# Almost-sure weighted occupation frequencies

This mixed adapter uses the independently proved finite-word moments and the
actual Bernoulli infinite-product measure. Its final theorem does not assume
normality of the input or an occupation-frequency/ergodic theorem.
-/

@[expose] public section


namespace Agafonov
open MeasureTheory Filter
open scoped BigOperators ENNReal
open Topology
namespace LetterDistribution
variable {b : ℕ}

/-- The shared real letter distribution, as a Mathlib probability mass function. -/
noncomputable def toPMF (α : LetterDistribution b) : PMF (Fin b) :=
  BernoulliFinite.letterPMF α.prob α.nonneg α.sum_eq_one

/-- The actual Bernoulli infinite-product measure with the shared letter law. -/
noncomputable def bernoulli (α : LetterDistribution b) : Measure (ℕ → Fin b) :=
  DoobSelection.bernoulli α.toPMF.toMeasure

instance bernoulli_isProbability (α : LetterDistribution b) : IsProbabilityMeasure α.bernoulli := by
  unfold bernoulli
  infer_instance

theorem bernoulli_prefix_predicate (α : LetterDistribution b) (n : ℕ)
    (P : (Fin n → Fin b) → Prop) [DecidablePred P] :
    α.bernoulli {x | P (fun i => x i)} =
      ENNReal.ofReal (∑ w ∈ Finset.univ.filter P, α.wordMass (List.ofFn w)) := by
  have h := BernoulliFinite.bernoulli_prefix_predicate α.prob α.nonneg α.sum_eq_one n P
  have heq : {x : ℕ → Fin b | P (DoobSelection.prefixVector n x)} =
      {x | P (fun i => x i)} := rfl
  rw [heq] at h
  simpa only [bernoulli, toPMF, wordMass_ofFn] using h


end LetterDistribution
namespace Selector
variable {b : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
/-- The finite second-moment estimate controls the genuine Bernoulli deviation event. -/
theorem measure_pathReward_deviation_le (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (F : Q → Fin b → ℝ) (m C : ℝ) (q : Q)
    (hbound : ∀ n, α.wordExpect n (fun w => (M.pathReward F q w - (n : ℝ) * m) ^ 2) ≤ C * (n + 1))
    (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    α.bernoulli {x | ε ≤ |M.pathReward F q (prefixList x n) / n - m|} ≤
      ENNReal.ofReal (C * (n + 1) / (n : ℝ) ^ 2 / ε ^ 2) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show {x | ε ≤ |M.pathReward F q (prefixList x n) / n - m|} =
    {x | (fun w : Fin n → Fin b => ε ≤ |M.pathReward F q (List.ofFn w) / n - m|)
      (fun i => x i)} from rfl]
  rw [α.bernoulli_prefix_predicate n
    (fun w : Fin n → Fin b => ε ≤ |M.pathReward F q (List.ofFn w) / n - m|)]
  apply ENNReal.ofReal_le_ofReal
  have hc := finite_weighted_chebyshev_div
    (fun w : Fin n → Fin b => α.wordMass (List.ofFn w))
    (fun w => M.pathReward F q (List.ofFn w) / n - m) ε
    (fun w => α.wordMass_nonneg _) hε
  apply hc.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
  have heq (w : Fin n → Fin b) :
      (M.pathReward F q (List.ofFn w) / n - m) ^ 2 =
        (M.pathReward F q (List.ofFn w) - (n : ℝ) * m) ^ 2 / (n : ℝ) ^ 2 := by field_simp
  simp_rw [heq, ← mul_div_assoc]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [α.wordExpect_eq_sum] using hbound n

omit [Fintype Q] [DecidableEq Q] in
/-- Nonnegative rewards accumulate monotonically as the input prefix grows. -/
theorem pathReward_prefix_monotone (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (hF : ∀ q a, 0 ≤ F q a) (x : ℕ → Fin b) (q : Q) :
    Monotone (fun n => M.pathReward F q (prefixList x n)) := by
  have hnonneg (w : List (Fin b)) (q : Q) : 0 ≤ M.pathReward F q w := by
    induction w generalizing q with
    | nil => simp
    | cons a w ih => exact add_nonneg (hF q a) (ih _)
  intro n k hnk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  change M.pathReward F q (prefixList x n) ≤ M.pathReward F q (prefixList x (n + d))
  rw [prefix_add, M.pathReward_append]
  exact le_add_of_nonneg_right (hnonneg _ _)

/-- Occupation averages converge almost surely, with no input-normality hypothesis. -/
theorem ae_pathReward_tendsto (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r)
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary (M.transitionMatrix α) π)
    (F : Q → Fin b → ℝ) (hF : ∀ q a, 0 ≤ F q a) (q : Q) :
    ∀ᵐ x ∂α.bernoulli,
      Tendsto (fun n : ℕ => M.pathReward F q (prefixList x n) / n)
        atTop (𝓝 (stationaryRewardMean α π F)) := by
  obtain ⟨C, hC, hbound⟩ := M.exists_pathReward_second_moment_bound α hα hM hπ F
  have hsquare : ∀ᵐ x ∂α.bernoulli,
      Tendsto (fun n : ℕ => M.pathReward F q (prefixList x ((n + 1) ^ 2)) /
        ((n + 1) ^ 2 : ℕ)) atTop (𝓝 (stationaryRewardMean α π F)) := by
    apply ae_tendsto_of_quadratic_tail α.bernoulli _ _ (2 * C)
    intro n ε hε
    have h := M.measure_pathReward_deviation_le α F (stationaryRewardMean α π F) C q
      (fun n => hbound n q) ((n + 1) ^ 2) (by positivity) ε hε
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
    have hn : (1 : ℝ) ≤ n + 1 := by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hsq : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    push_cast
    calc
      _ ≤ (2 * C * ((n : ℝ) + 1) ^ 2) / (((n : ℝ) + 1) ^ 2) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith [mul_nonneg hC (by nlinarith : 0 ≤ ((n : ℝ) + 1) ^ 2 - 1)]
      _ = _ := by field_simp
  filter_upwards [hsquare] with x hx
  exact tendsto_div_of_square_subsequence _ _ (M.pathReward_prefix_monotone F hF x q) hx

/-- The source's almost-sure state-letter frequencies, simultaneously for all states and letters. -/
theorem exists_ae_stateLetter_frequencies (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r) :
    ∃ π : Q → ℝ,
      FiniteMarkov.IsStationary (M.transitionMatrix α) π ∧ (∀ r, 0 < π r) ∧
      ∀ᵐ x ∂α.bernoulli, ∀ q r a,
        Tendsto (fun n : ℕ => (M.stateLetterCount x q r a n : ℝ) / n)
          atTop (𝓝 (π r * α.prob a)) := by
  obtain ⟨π, hπ, hp, _, _, _⟩ := M.exists_stationary_cesaro α hα hM
  refine ⟨π, hπ, hp, ?_⟩
  apply ae_all_iff.mpr
  intro q
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro a
  have h := M.ae_pathReward_tendsto α hα hM hπ
    (fun s c => if s = r ∧ c = a then 1 else 0)
    (by intro s c; split <;> norm_num) q
  simpa only [← M.stateLetterCount_eq_pathReward, stationaryRewardMean_stateLetter] using h

/-- Number of visits to r before reading the current letter, over positions below n. -/
noncomputable def stateCount (M : Selector (Fin b) Q) (x : ℕ → Fin b)
    (q r : Q) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if M.run q (prefixList x i) = r then 1 else 0

omit [Fintype Q] in
theorem stateCount_eq_sum_stateLetterCount (M : Selector (Fin b) Q)
    (x : ℕ → Fin b) (q r : Q) (n : ℕ) :
    M.stateCount x q r n = ∑ a, M.stateLetterCount x q r a n := by
  simp only [stateCount, stateLetterCount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_and]

/-- Both state and state-letter occupation laws, simultaneously and with produced π. -/
theorem exists_ae_occupation_frequencies (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r) :
    ∃ π : Q → ℝ,
      FiniteMarkov.IsStationary (M.transitionMatrix α) π ∧ (∀ r, 0 < π r) ∧
      ∀ᵐ x ∂α.bernoulli,
        (∀ q r, Tendsto (fun n : ℕ => (M.stateCount x q r n : ℝ) / n) atTop (𝓝 (π r))) ∧
        (∀ q r a, Tendsto (fun n : ℕ => (M.stateLetterCount x q r a n : ℝ) / n)
          atTop (𝓝 (π r * α.prob a))) := by
  obtain ⟨π, hπ, hp, hf⟩ := M.exists_ae_stateLetter_frequencies α hα hM
  refine ⟨π, hπ, hp, ?_⟩
  filter_upwards [hf] with x hx
  refine ⟨?_, hx⟩
  intro q r
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin b)) (fun a _ => hx q r a)
  simpa only [← Finset.sum_div, ← Nat.cast_sum, ← M.stateCount_eq_sum_stateLetterCount,
    ← Finset.mul_sum, α.sum_eq_one, mul_one] using h

/-- The inclusive original-source convention for almost-sure state-letter frequencies. -/
theorem exists_ae_stateLetter_frequencies_inclusive (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r) :
    ∃ π : Q → ℝ,
      FiniteMarkov.IsStationary (M.transitionMatrix α) π ∧ (∀ r, 0 < π r) ∧
      ∀ᵐ x ∂α.bernoulli, ∀ q r a,
        Tendsto (fun n : ℕ => (M.stateLetterCount x q r a (n + 1) : ℝ) / n)
          atTop (𝓝 (π r * α.prob a)) := by
  obtain ⟨π, hπ, hp, hf⟩ := M.exists_ae_stateLetter_frequencies α hα hM
  refine ⟨π, hπ, hp, ?_⟩
  filter_upwards [hf] with x hx
  exact fun q r a => M.stateLetterCount_inclusive_tendsto x q r a (hx q r a)

/-- Exact inclusive `k ≤ n` versions of both original occupation displays. -/
theorem exists_ae_occupation_frequencies_inclusive (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r) :
    ∃ π : Q → ℝ,
      FiniteMarkov.IsStationary (M.transitionMatrix α) π ∧ (∀ r, 0 < π r) ∧
      ∀ᵐ x ∂α.bernoulli,
        (∀ q r, Tendsto (fun n : ℕ => (M.stateCount x q r (n + 1) : ℝ) / n) atTop (𝓝 (π r))) ∧
        (∀ q r a, Tendsto (fun n : ℕ => (M.stateLetterCount x q r a (n + 1) : ℝ) / n)
          atTop (𝓝 (π r * α.prob a))) := by
  obtain ⟨π, hπ, hp, hf⟩ := M.exists_ae_stateLetter_frequencies_inclusive α hα hM
  refine ⟨π, hπ, hp, ?_⟩
  filter_upwards [hf] with x hx
  refine ⟨?_, hx⟩
  intro q r
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin b)) (fun a _ => hx q r a)
  simpa only [← Finset.sum_div, ← Nat.cast_sum, ← M.stateCount_eq_sum_stateLetterCount,
    ← Finset.mul_sum, α.sum_eq_one, mul_one] using h

end Selector
end Agafonov
