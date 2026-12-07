/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedRecurrent

/-! Positive selection density and letter frequencies from the proved weighted occupation theorem.
  -/

@[expose] public section


namespace Agafonov
open Filter Topology
open scoped BigOperators
noncomputable section
namespace Selector
variable {b : ℕ} {Q : Type*}

/-- The selected length is the occupation reward of the selecting states. -/
theorem select_length_eq_pathReward (M : Selector (Fin b) Q) (q : Q) (w : List (Fin b)) :
    ((M.select q w).length : ℝ) = M.pathReward (fun q _ => if M.keep q then 1 else 0) q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    cases h : M.keep q <;> simp [select, h, ih, Nat.cast_add, Nat.cast_one, add_comm]

/-- Selected letter counts are the corresponding pre-read state/current-letter reward. -/
theorem select_count_eq_pathReward (M : Selector (Fin b) Q) (q : Q)
    (w : List (Fin b)) (a : Fin b) :
    ((M.select q w).count a : ℝ) =
      M.pathReward (fun q c => if M.keep q = true ∧ c = a then 1 else 0) q w := by
  induction w generalizing q with
  | nil => simp
  | cons c w ih =>
    cases h : M.keep q <;> by_cases ha : c = a <;>
      simp [select, h, ha, ih, Ne.symm, add_comm]

/-- An infinite output necessarily witnesses a selecting state. -/
theorem InfiniteOutput.exists_keep {M : Selector (Fin b) Q} {x : ℕ → Fin b}
    (hI : M.InfiniteOutput x) : ∃ q, M.keep q = true := by
  by_contra h
  push Not at h
  have hempty : ∀ w q, M.select q w = [] := by
    intro w
    induction w with
    | nil => simp
    | cons a w ih => intro q; simp [select, h q, ih]
  obtain ⟨n, hn⟩ := hI 1
  simp [hempty] at hn

variable [Fintype Q] [DecidableEq Q]

/-- Total stationary mass of the selecting states. -/
def keepMass (M : Selector (Fin b) Q) (π : Q → ℝ) : ℝ :=
  ∑ q, if M.keep q then π q else 0

omit [DecidableEq Q] in
/-- Infinitude and positivity of every stationary state mass give positive output density. -/
theorem keepMass_pos (M : Selector (Fin b) Q) {π : Q → ℝ}
    (hπ : ∀ q, 0 < π q) (hk : ∃ q, M.keep q = true) : 0 < M.keepMass π := by
  obtain ⟨q, hq⟩ := hk
  apply Finset.sum_pos'
  · intro r _
    split
    · exact (hπ r).le
    · exact le_rfl
  · exact ⟨q, Finset.mem_univ q, by simpa [hq] using hπ q⟩

omit [DecidableEq Q] in
theorem stationaryRewardMean_keep (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (π : Q → ℝ) :
    stationaryRewardMean α π (fun q _ => if M.keep q then 1 else 0) = M.keepMass π := by
  apply Finset.sum_congr rfl
  intro q _
  cases hq : M.keep q <;> simp [hq, α.sum_eq_one]

omit [DecidableEq Q] in
theorem stationaryRewardMean_keep_letter (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (π : Q → ℝ) (a : Fin b) :
    stationaryRewardMean α π (fun q c => if M.keep q = true ∧ c = a then 1 else 0) =
      M.keepMass π * α.prob a := by
  rw [keepMass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  cases hq : M.keep q <;> simp [hq]

omit [Fintype Q] [DecidableEq Q] in
/-- Strongly connected selectors have an exact positive density and weighted letter counts.
All stationary and occupation conclusions are supplied by the earlier proved theorem. -/
theorem exists_selection_frequencies_of_stronglyConnected [Finite Q] (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r)
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (hI : M.InfiniteOutput x) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n : ℕ => ((M.select M.start (prefixList x n)).length : ℝ) / n)
        atTop (𝓝 d) ∧
      ∀ a, Tendsto (fun n : ℕ => ((M.select M.start (prefixList x n)).count a : ℝ) / n)
        atTop (𝓝 (d * α.prob a)) := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨π, hπ, hpos, _, _, _⟩ := M.exists_stationary_cesaro α hα hM
  refine ⟨M.keepMass π, M.keepMass_pos hpos hI.exists_keep, ?_, ?_⟩
  · have h := M.normal_pathReward_tendsto α hα hM hπ hx
      (fun q _ => if M.keep q then 1 else 0) M.start
    simpa only [← M.select_length_eq_pathReward, M.stationaryRewardMean_keep] using h
  · intro a
    have h := M.normal_pathReward_tendsto α hα hM hπ hx
      (fun q c => if M.keep q = true ∧ c = a then 1 else 0) M.start
    simpa only [← M.select_count_eq_pathReward, M.stationaryRewardMean_keep_letter] using h

omit [Fintype Q] [DecidableEq Q] in
/-- Every finite selector with infinite output has positive density on every full-support
Bernoulli-normal input, with exact letter counts. No recurrence or density is assumed. -/
theorem exists_weighted_selection_frequencies [Finite Q] (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport)
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (hI : M.InfiniteOutput x) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n : ℕ => ((M.select M.start (prefixList x n)).length : ℝ) / n)
        atTop (𝓝 d) ∧
      ∀ a, Tendsto (fun n : ℕ => ((M.select M.start (prefixList x n)).count a : ℝ) / n)
        atTop (𝓝 (d * α.prob a)) := by
  classical
  obtain ⟨s, hs⟩ := M.weightedNormal_reaches_closedState α hα hx
  let r := M.run M.start (prefixList x s)
  let N := M.reachableSelector r
  have hN := M.reachableSelector_stronglyConnected hs
  have hx' := (isWeightedNormal_shift_iff α x s).mpr hx
  obtain ⟨d, hd, hl, hc⟩ := N.exists_selection_frequencies_of_stronglyConnected α hα hN hx'
    (hI.reachable_tail s)
  simp only [N, reachableSelector_select] at hl hc
  refine ⟨d, hd, ?_, ?_⟩
  · apply frequency_tendsto_of_bounded_difference _ _ s d _ hl
    intro n
    change |((M.select M.start (prefixList x n)).length : ℝ) -
      (M.select r (prefixList (fun i => x (s + i)) n)).length| ≤ s
    rw [abs_sub_comm]
    exact M.select_stat_shift_bound x s List.length (fun _ _ => List.length_append) (fun _ =>
      le_rfl) n
  · intro a
    apply frequency_tendsto_of_bounded_difference _ _ s (d * α.prob a) _ (hc a)
    intro n
    change |((M.select M.start (prefixList x n)).count a : ℝ) -
      (M.select r (prefixList (fun i => x (s + i)) n)).count a| ≤ s
    rw [abs_sub_comm]
    exact M.select_stat_shift_bound x s (fun w => w.count a) (fun _ _ => List.count_append)
      (fun _ => List.count_le_length) n

omit [Fintype Q] [DecidableEq Q] in
/-- Infinite finite-state selection preserves single-letter frequencies. -/
theorem simplyWeightedNormal_output [Finite Q] (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport)
    {x y : ℕ → Fin b} (hx : IsWeightedNormal α x)
    (hI : M.InfiniteOutput x) (hy : M.Produces x y) : IsSimplyWeightedNormal α y := by
  apply (M.simplyWeightedNormal_iff_selected_frequency hI hy).mpr
  obtain ⟨d, hd, hl, hc⟩ := M.exists_weighted_selection_frequencies α hα hx hI
  intro a
  have h := (hc a).div hl (ne_of_gt hd)
  have he : d * α.prob a / d = α.prob a := by field_simp
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact div_div_div_cancel_right₀ hn0 _ _

end Selector
end
end Agafonov
