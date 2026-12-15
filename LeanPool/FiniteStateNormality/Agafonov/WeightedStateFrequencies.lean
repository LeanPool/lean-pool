/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NormalOccupationTransfer

/-! Schnorr--Stimm Lemma 4.5 in its weighted, pre-read-state convention. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators
open Filter Topology
namespace Selector
variable {b : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
/-- Exact sum over pre-read state/current-letter pairs. -/
theorem pathReward_prefix_eq_sum (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (x : ℕ → Fin b) (q : Q) (n : ℕ) :
    M.pathReward F q (prefixList x n) =
      ∑ i ∈ Finset.range n, F (M.run q (prefixList x i)) (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefix_add, M.pathReward_append, Finset.sum_range_succ, ih]
    simp [prefixList, List.ofFn_succ]

/-- Number of input positions below n with the specified pre-read state and letter. -/
noncomputable def stateLetterCount (M : Selector (Fin b) Q) (x : ℕ → Fin b)
    (q r : Q) (a : Fin b) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if M.run q (prefixList x i) = r ∧ x i = a then 1 else 0

omit [Fintype Q] in
theorem stateLetterCount_eq_pathReward (M : Selector (Fin b) Q) (x : ℕ → Fin b)
    (q r : Q) (a : Fin b) (n : ℕ) :
    (M.stateLetterCount x q r a n : ℝ) =
      M.pathReward (fun s c => if s = r ∧ c = a then 1 else 0) q (prefixList x n) := by
  rw [M.pathReward_prefix_eq_sum]
  simp [stateLetterCount]

theorem stationaryRewardMean_stateLetter (α : LetterDistribution b) (π : Q → ℝ)
    (r : Q) (a : Fin b) :
    stationaryRewardMean α π (fun s c => if s = r ∧ c = a then 1 else 0) = π r * α.prob a := by
  simp [stationaryRewardMean, ite_and, mul_ite]

/-- Weighted Schnorr--Stimm Lemma 4.5 with no assumed stationary law, typicality,
frequency limit, irreducibility certificate, or aperiodicity in its hypotheses. -/
theorem exists_normal_stateLetter_frequencies (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r) :
    ∃ π : Q → ℝ,
      FiniteMarkov.IsStationary (M.transitionMatrix α) π ∧
      (∀ r, 0 < π r) ∧
      (∀ ρ, FiniteMarkov.IsStationary (M.transitionMatrix α) ρ → ρ = π) ∧
      ∀ x : ℕ → Fin b, IsWeightedNormal α x → ∀ q r a,
        Tendsto (fun n : ℕ => (M.stateLetterCount x q r a n : ℝ) / n)
          atTop (𝓝 (π r * α.prob a)) := by
  obtain ⟨π, hπ, hpos, huniq, _, _⟩ := M.exists_stationary_cesaro α hα hM
  refine ⟨π, hπ, hpos, huniq, ?_⟩
  intro x hx q r a
  have h := M.normal_pathReward_tendsto α hα hM hπ hx
    (fun s c => if s = r ∧ c = a then 1 else 0) q
  simpa only [← M.stateLetterCount_eq_pathReward x q r a,
    stationaryRewardMean_stateLetter] using h

omit [Fintype Q] in
@[simp] theorem stateLetterCount_succ (M : Selector (Fin b) Q) (x : ℕ → Fin b)
    (q r : Q) (a : Fin b) (n : ℕ) :
    M.stateLetterCount x q r a (n + 1) = M.stateLetterCount x q r a n +
      if M.run q (prefixList x n) = r ∧ x n = a then 1 else 0 := by
  simp only [stateLetterCount, Finset.sum_range_succ]

omit [Fintype Q] in
/-- Adding the source's final observation changes the numerator by at most one. -/
theorem stateLetterCount_inclusive_tendsto (M : Selector (Fin b) Q)
    (x : ℕ → Fin b) (q r : Q) (a : Fin b) {p : ℝ}
    (h : Tendsto (fun n : ℕ => (M.stateLetterCount x q r a n : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (M.stateLetterCount x q r a (n + 1) : ℝ) / n) atTop (𝓝 p) := by
  let I : ℕ → ℝ := fun n => if M.run q (prefixList x n) = r ∧ x n = a then 1 else 0
  have hI : Tendsto (fun n : ℕ => I n / n) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun n => ?_)
      (Filter.Eventually.of_forall fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    · exact div_nonneg (by dsimp [I]; split <;> norm_num) (Nat.cast_nonneg _)
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      dsimp [I]
      split <;> norm_num
  have hh := h.add hI
  simp only [add_zero] at hh
  convert hh using 1
  funext n
  simp [stateLetterCount_succ, I, add_div]

/-- Literal inclusive `k ≤ n` version of the original state-letter frequency. -/
theorem exists_normal_stateLetter_frequencies_inclusive (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r) :
    ∃ π : Q → ℝ,
      FiniteMarkov.IsStationary (M.transitionMatrix α) π ∧ (∀ r, 0 < π r) ∧
      ∀ x : ℕ → Fin b, IsWeightedNormal α x → ∀ q r a,
        Tendsto (fun n : ℕ => (M.stateLetterCount x q r a (n + 1) : ℝ) / n)
          atTop (𝓝 (π r * α.prob a)) := by
  obtain ⟨π, hπ, hp, _, hf⟩ := M.exists_normal_stateLetter_frequencies α hα hM
  exact ⟨π, hπ, hp, fun x hx q r a => M.stateLetterCount_inclusive_tendsto x q r a (hf x hx q r a)⟩

end Selector
end Agafonov
