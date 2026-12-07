/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.UniformGambler

/-!
# Separation of one and two accounts

Dai, Lathrop, Lutz and Mayordomo (2004), Lemmas 4.3–4.4.
Along successive all-zero histories the relative weights of the
two opposite bets change, giving infinitely many child ratios.
-/

@[expose] public section



namespace Agafonov.FSD

open scoped BigOperators

open Classical in
private theorem opposite_zero_returns (n : ℕ) :
    oppositeBets.multiplier (0 : Fin 2) (0 : Fin 1) (List.replicate n false) = (4/3 : ℚ)^n ∧
    oppositeBets.multiplier (1 : Fin 2) (0 : Fin 1) (List.replicate n false) = (2/3 : ℚ)^n := by
  induction n with
  | zero => simp [Gambler.multiplier]
  | succ n ih =>
    simp only [List.replicate_succ, Gambler.multiplier]
    change 2 * (1 - (1/3 : ℚ)) * oppositeBets.multiplier (0 : Fin 2) (0 : Fin 1) (List.replicate n
      false) = _ ∧
      2 * (1 - (2/3 : ℚ)) * oppositeBets.multiplier (1 : Fin 2) (0 : Fin 1) (List.replicate n
        false) = _
    rw [ih.1, ih.2, pow_succ', pow_succ']
    norm_num

open Classical in
private theorem opposite_zero_capital (n : ℕ) :
    oppositeBets.capital (List.replicate n false) =
      (1/2 : ℚ) * (4/3)^n + (1/2 : ℚ) * (2/3)^n := by
  rw [opposite_capital_eq]
  rw [(opposite_zero_returns n).1, (opposite_zero_returns n).2]

open Classical in
private theorem opposite_zero_true_capital (n : ℕ) :
    oppositeBets.capital (List.replicate n false ++ [true]) =
      (1/2 : ℚ) * (4/3)^n * (2/3) + (1/2 : ℚ) * (2/3)^n * (4/3) := by
  let w := List.replicate n false
  have hstate : oppositeBets.runFrom oppositeBets.start w = (0 : Fin 1) := Subsingleton.elim (α :=
    Fin 1) _ _
  rw [opposite_capital_eq]
  erw [Gambler.multiplier_append oppositeBets (0 : Fin 2) (0 : Fin 1) w [true],
    Gambler.multiplier_append oppositeBets (1 : Fin 2) (0 : Fin 1) w [true]]
  change _ = (1/2 : ℚ) * (4/3)^n * (2/3) + (1/2 : ℚ) * (2/3)^n * (4/3)
  change (1/2 : ℚ) * (oppositeBets.multiplier (0 : Fin 2) (0 : Fin 1) w *
      oppositeBets.multiplier (0 : Fin 2) (oppositeBets.runFrom oppositeBets.start w) [true]) +
    (1/2 : ℚ) * (oppositeBets.multiplier (1 : Fin 2) (0 : Fin 1) w *
      oppositeBets.multiplier (1 : Fin 2) (oppositeBets.runFrom oppositeBets.start w) [true]) = _
  rw [hstate]
  change (1/2 : ℚ) * (oppositeBets.multiplier (0 : Fin 2) (0 : Fin 1) w * (2 * (1/3) * 1)) +
    (1/2 : ℚ) * (oppositeBets.multiplier (1 : Fin 2) (0 : Fin 1) w * (2 * (2/3) * 1)) = _
  rw [(opposite_zero_returns n).1, (opposite_zero_returns n).2]
  ring

open Classical in
private def odds (n : ℕ) : ℚ := (2/3) * ((2 : ℚ)^n + 2) / ((2 : ℚ)^n + 1)

open Classical in
private theorem opposite_odds (n : ℕ) :
    odds n = oppositeBets.capital (List.replicate n false ++ [true]) /
      oppositeBets.capital (List.replicate n false) := by
  rw [opposite_zero_capital, opposite_zero_true_capital]
  have hpow : (4/3 : ℚ)^n = (2 : ℚ)^n * (2/3 : ℚ)^n := by rw [← mul_pow]; norm_num
  have hp : 0 < (2/3 : ℚ)^n := by positivity
  have hq : 0 < (2 : ℚ)^n := by positivity
  rw [hpow]
  unfold odds
  have hd : 0 < (1/2 : ℚ) * (2 : ℚ)^n * (2/3 : ℚ)^n +
      (1/2 : ℚ) * (2/3 : ℚ)^n := by positivity
  have hd' : 0 < (1/2 : ℚ) * ((2 : ℚ)^n * (2/3 : ℚ)^n) +
      (1/2 : ℚ) * (2/3 : ℚ)^n := by simpa only [mul_assoc] using hd
  apply (div_eq_div_iff (add_pos hq zero_lt_one).ne' hd'.ne').mpr
  ring

open Classical in
private theorem odds_antitone : StrictAnti odds := by
  intro n m hnm
  have hpow : (2 : ℚ)^n < (2 : ℚ)^m :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)) hnm
  have hn : 0 < (2 : ℚ)^n + 1 := by positivity
  have hm : 0 < (2 : ℚ)^m + 1 := by positivity
  unfold odds
  apply (div_lt_div_iff₀ hm hn).mpr
  nlinarith

open Classical in
/-- The opposite-bet process cannot be realized with one account (DLLM 4.3). -/
theorem oppositeBetsSeparation_holds : oppositeBetsSeparationStatement := by
  rintro ⟨G, hG, he⟩
  have hfinite := finiteRatios_holds G hG
  apply (Set.infinite_range_of_injective odds_antitone.injective)
  apply hfinite.subset
  rintro x ⟨n, rfl⟩
  refine ⟨List.replicate n false, ?_, ?_⟩
  · rw [he, opposite_zero_capital]
    positivity
  · rw [he]
    exact opposite_odds n

open Classical in
/-- Even a sum of two one-account s-gales may require two accounts (DLLM 4.4). -/
theorem sumSeparation_holds : sumSeparationStatement := by
  intro s _
  let G := oppositeBets.account (0 : Fin 2)
  let H := oppositeBets.account (1 : Fin 2)
  refine ⟨G, H, rfl, rfl, ?_⟩
  rintro ⟨K, hk, he⟩
  apply oppositeBetsSeparation_holds
  refine ⟨K, hk, funext fun w => ?_⟩
  have h := he w
  have hs : oppositeBets.gale s w = G.gale s w + H.gale s w := by
    rw [gale_eq_sum_accounts]
    change (∑ j : Fin 2, (oppositeBets.account j).gale s w) = _
    rw [Fin.sum_univ_two]
  rw [← hs] at h
  have hp : (2 : ℝ) ^ ((s - 1) * w.length) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  unfold Gambler.gale at h
  exact_mod_cast (mul_left_cancel₀ hp h)


end Agafonov.FSD
