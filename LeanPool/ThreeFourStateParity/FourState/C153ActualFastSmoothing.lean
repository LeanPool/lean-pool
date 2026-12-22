/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153ResetLaw
/-! # Actual Poisson reset smoothing, with the constants of (D1) -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.FastSmoothing

open IntegerSmoothing CXS61Lean3.TV

private theorem free_card (n : ℕ) (e : Fin (blocks n) → Bool × Bool) :
    Fintype.card {i : Fin (blocks n) // freeBit e i = true} = (occupied (freeBit e)).card :=
  Fintype.card_subtype (fun i ↦ freeBit e i = true)

/-- The exact finite reset law satisfies the mean binomial second difference
at the number of independent zero-endpoint tests. -/
theorem atCount_second_bound (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    ‖secondTwoCLM (atCount n p)‖ ≤
      binExpect (blocks n) ((1 - p) ^ 2) (fun k ↦ secondDiffL1 k p) := by
  classical
  rw [atCount_conditional]
  let K (e : Fin (blocks n) → Bool × Bool) :=
    Fintype.card {i : Fin (blocks n) // freeBit e i = true}
  let g (e : Fin (blocks n) → Bool × Bool) (t : Fin (tailSize n) → Bool)
      (r : {x : Fin (blocks n) // ¬freeBit e x = true} → Bool) :=
    stretch (retainedCount n e t r : ℤ) (integerBinomial (K e) p)
  have hnan (e : Fin (blocks n) → Bool × Bool) (t : Fin (tailSize n) → Bool) :
      ‖secondTwoCLM (∑ r : {x : Fin (blocks n) // ¬freeBit e x = true} → Bool,
        independentWeight p r • g e t r)‖ ≤ secondDiffL1 (K e) p := by
    refine (norm_secondTwo_finmix _ _ _ (fun _ _ ↦ independentWeight_nonneg hp hp₁ _)).trans_eq ?_
    simp only [secondTwoCLM_apply, g, conditional_binomial_second_diff_norm]
    rw [← Finset.sum_mul, sum_independentWeight, one_mul]
  have htail (e : Fin (blocks n) → Bool × Bool) :
      ‖secondTwoCLM (∑ t : Fin (tailSize n) → Bool, independentWeight p t •
        ∑ r : {x : Fin (blocks n) // ¬freeBit e x = true} → Bool,
          independentWeight p r • g e t r)‖ ≤ secondDiffL1 (K e) p := by
    refine (norm_secondTwo_finmix _ _ _ (fun _ _ ↦ independentWeight_nonneg hp hp₁ _)).trans ?_
    calc
      _ ≤ ∑ t : Fin (tailSize n) → Bool, independentWeight p t * secondDiffL1 (K e) p :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hnan e t)
          (independentWeight_nonneg hp hp₁ t)
      _ = _ := by rw [← Finset.sum_mul, sum_independentWeight, one_mul]
  apply (norm_secondTwo_finmix _ _ _ (fun _ _ ↦ endpointWeight_nonneg hp hp₁ _)).trans
  calc
    _ ≤ ∑ e : Fin (blocks n) → Bool × Bool,
        endpointWeight p e * secondDiffL1 (K e) p :=
      Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (htail e)
        (endpointWeight_nonneg hp hp₁ e)
    _ = _ := by
      simp_rw [K, free_card]
      simpa only [Fintype.card_fin] using
        eligible_count_expect (ι := Fin (blocks n)) p (fun k ↦ secondDiffL1 k p)

/-- Endpoint mass of the reset process with Poisson attempt count. -/
def poissonReset (rate : ℝ≥0) (p : ℝ) : Mass :=
  ∑' n : ℕ, poissonNat rate n • atCount n p

private theorem binExpect_summable (rate : ℝ≥0) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    Summable (fun n : ℕ ↦ poissonNat rate n *
      binExpect (blocks n) ((1 - p) ^ 2) (fun k ↦ secondDiffL1 k p)) := by
  let A := Real.sqrt 2 / (p * (1 - p) * (1 - p) ^ 2)
  have hq0 : 0 < (1 - p) ^ 2 := by positivity
  have hq1 : (1 - p) ^ 2 ≤ 1 := by
    nlinarith only [hp, hp₁, mul_nonneg hp.le (sub_nonneg.mpr hp₁.le)]
  apply Summable.of_nonneg_of_le _ _ ((poissonNat_hasSum rate).mul_right A).summable
  · intro n
    refine mul_nonneg (poissonNat_nonneg _ _) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg (binMass_nonneg _ hq0.le hq1 k) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · intro n
    refine mul_le_mul_of_nonneg_left ((binomial_averaged_secondDiff_bound
      (blocks n) hp hp₁ hq0 hq1).trans ?_) (poissonNat_nonneg _ _)
    unfold A
    apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    have h : 1 ≤ (blocks n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right (by positivity) h

theorem poissonReset_mixture_bound (rate : ℝ≥0) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    ‖secondTwoCLM (poissonReset rate p)‖ ≤
      ∑' n : ℕ, poissonNat rate n *
        binExpect (blocks n) ((1 - p) ^ 2) (fun k ↦ secondDiffL1 k p) :=
  norm_secondTwo_poisson_mix_le (atCount · p) (fun n ↦ norm_atCount_le n hp.le hp₁.le)
    (fun n ↦ atCount_second_bound n hp.le hp₁.le) (binExpect_summable rate hp hp₁)

/-- Actual reset law at time (t) of the fast two-state factor: transition
intensities (h) and (M), attempt rate (h+M), and stationary bit bias
(h/(h+M)). The marks are the actual bit flips, including zero marks for null attempts. -/
def fastLaw (h M t : ℝ≥0) : Mass :=
  poissonReset ((h + M) * t) ((h : ℝ) / ((h : ℝ) + M))

/-- Appendix D.1 for the actual fast reset law, without a fixed-count approximation. -/
theorem fast_law_D1 {h M t : ℝ≥0} (hh : 0 < h) (hM : 0 < M) (ht : 0 < t)
    (hp37 : (h : ℝ) / ((h : ℝ) + M) ≤ 1 / 37) :
    ‖diffTwo (diffTwo (fastLaw h M t))‖ ≤
      3 * Real.sqrt 2 / ((h : ℝ) * t * (1 - (h : ℝ) / ((h : ℝ) + M)) ^ 3) ∧
    3 * Real.sqrt 2 / ((h : ℝ) * t * (1 - (h : ℝ) / ((h : ℝ) + M)) ^ 3) ≤
      5 / ((h : ℝ) * t) := by
  change ‖secondTwoCLM (fastLaw h M t)‖ ≤ _ ∧ _ ≤ _
  have hhr : 0 < (h : ℝ) := by exact_mod_cast hh
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  let p := (h : ℝ) / ((h : ℝ) + M)
  let rate := (h + M) * t
  have hp : 0 < p := by unfold p; positivity
  have hp₁ : p < 1 := hp37.trans_lt (by norm_num)
  have hr : 0 < rate := mul_pos (add_pos hh hM) ht
  have hrbind : (rate : ℝ) * p = (h : ℝ) * t := by
    dsimp [rate, p]
    field_simp
  constructor
  · refine (poissonReset_mixture_bound rate hp hp₁).trans ?_
    exact (averaged_second_difference hr hp hp₁).trans_eq (by rw [hrbind])
  · have hs : Real.sqrt 2 ≤ 10 / 7 := by rw [Real.sqrt_le_iff]; norm_num
    have hpow : (36 / 37 : ℝ) ^ 3 ≤ (1 - p) ^ 3 := by
      gcongr
      linarith only [hp37]
    have hconst : 3 * Real.sqrt 2 ≤ 5 * (1 - p) ^ 3 := by linarith only [hs, hpow]
    change 3 * Real.sqrt 2 / ((h : ℝ) * t * (1 - p) ^ 3) ≤ 5 / ((h : ℝ) * t)
    refine (div_le_div_of_nonneg_right hconst (by positivity)).trans_eq ?_
    field_simp

/-- The precise (h=s, M=s^3) four-state-family fast smoothing rate of (D1),
at every positive real time, including the arbitrary late-time regime. -/
theorem four_state_fast_smoothing {s t : ℝ≥0} (hs : 6 ≤ s) (ht : 0 < t) :
    ‖diffTwo (diffTwo (fastLaw s (s ^ 3) t))‖ ≤ 5 / ((s : ℝ) * t) := by
  have hs₀ : 0 < s := (by norm_num : 0 < (6 : ℝ≥0)).trans_le hs
  have hsR : (6 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₀R : 0 < (s : ℝ) := by exact_mod_cast hs₀
  have hp : (s : ℝ) / ((s : ℝ) + ((s ^ 3 : ℝ≥0) : ℝ)) ≤ 1 / 37 := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 37)]
    have hh : (36 : ℝ) * s ≤ (s : ℝ) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right (show (36 : ℝ) ≤ (s : ℝ) ^ 2 by nlinarith) hs₀R.le
      nlinarith only [hm]
    linarith only [hh]
  obtain ⟨h₁, h₂⟩ := fast_law_D1 hs₀ (pow_pos hs₀ _) ht hp
  exact h₁.trans h₂

end C153.FastSmoothing
