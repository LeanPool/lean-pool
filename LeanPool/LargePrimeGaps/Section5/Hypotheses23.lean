/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section5.ExplicitValues

/-!
# §5.3: the hypotheses of Theorem A hold on all of range III once `ℓ ≥ 23`

`theoremA_hyps_of_ell_ge_23`: for `ℓ = log h ≥ 23` and every `x > h` in range III
(`log (x-1) ≥ ℓ^{4/3}`, `log₂ (x-1) ≤ L₂* = ℓ^{1/3} (log ℓ)^{2/3}`), the parameters `ε = 1/10`,
`l = h`, `m = x + h - 1` satisfy every hypothesis of Theorem A: `m ≥ 16`, `2 ≤ l < m`,
`l ≥ 4 (log m)² log₂ m / ε` and `N ≥ 2`.

With `t = ℓ^{1/3}` (so `t ≥ 2.8438`) and `L = L₂* ≥ log₂ m - log 2`:
* `N ≥ 2` reduces to `t⁴ - 16 log t ≥ 2 + 2t³` (`nodeCount_hyp_of_ell_ge_23`,
  `nodeCount_poly_nonneg`);
* the size condition reduces to `log 40 + (2 + 1/e)(L + log 2) ≤ t³`, with
  `L³ = t³ (log ℓ)² ≤ 9 t⁵/e²` (`size_hyp_of_ell_ge_23`, `pow_nine_le_of_cube_le`).
-/

@[expose] public section

namespace LargePrimeGaps

open Real

/-- `t⁴ − 2t³ − 2 − 16 (0.05 + t/2.8438) ≥ 0` for `t ≥ 2.8438`. -/
theorem nodeCount_poly_nonneg {t : ℝ} (ht : 2.8438 ≤ t) :
    2 + 2 * t ^ 3 + 16 * (5 / 100 + t / 2.8438) ≤ t ^ 4 := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ t = 2.8438 + d := ⟨t - 2.8438, by linarith, by ring⟩
  have h2 := pow_nonneg hd 2
  have h3 := pow_nonneg hd 3
  have h4 := pow_nonneg hd 4
  ring_nf
  ring_nf at h2 h3 h4
  linarith

/-- `(2.3679 L)⁹ ≤ (t³ − 5.331)⁹` from `L³ ≤ 1.2181 t⁵`, for `t ≥ 2.8438`. -/
theorem pow_nine_le_of_cube_le {t L : ℝ} (ht : 2.8438 ≤ t) (hL0 : 0 ≤ L)
    (hL : L ^ 3 ≤ 1.2181 * t ^ 5) :
    2.3679 * L ≤ t ^ 3 - 5.331 := by
  have ht3 : (22.998 : ℝ) ≤ t ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) ht 3; norm_num at this; linarith
  set w := t ^ 3 - 5.331 with hw
  have hw0 : 17.667 ≤ w := by linarith
  have h1 : t ^ 3 ≤ 1.302 * w := by nlinarith
  -- `(2.3679 L)^9 ≤ 16.18³ (t³)⁵ ≤ 16.18³ (1.302 w)⁵ ≤ w⁹`
  have h2 : (2.3679 * L) ^ 3 ≤ 16.18 * t ^ 5 := by
    have : (2.3679 : ℝ) ^ 3 * 1.2181 ≤ 16.18 := by norm_num
    calc (2.3679 * L) ^ 3 = 2.3679 ^ 3 * L ^ 3 := by ring
      _ ≤ 2.3679 ^ 3 * (1.2181 * t ^ 5) := by gcongr
      _ ≤ 16.18 * t ^ 5 := by nlinarith [pow_pos (show (0 : ℝ) < t by linarith) 5]
  have h3 : ((2.3679 * L) ^ 3) ^ 3 ≤ (16.18 * t ^ 5) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h2 3
  have h4 : (16.18 * t ^ 5) ^ 3 = 16.18 ^ 3 * (t ^ 3) ^ 5 := by ring
  have h5 : (t ^ 3) ^ 5 ≤ (1.302 * w) ^ 5 :=
    pow_le_pow_left₀ (by positivity) h1 5
  have h6 : (16.18 : ℝ) ^ 3 * (1.302 * w) ^ 5 ≤ w ^ 9 := by
    have hw4 : (17.667 : ℝ) ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ (by norm_num) hw0 4
    have e : (16.18 : ℝ) ^ 3 * (1.302 * w) ^ 5 = (16.18 ^ 3 * 1.302 ^ 5) * w ^ 5 := by ring
    have e' : w ^ 9 = w ^ 4 * w ^ 5 := by ring
    rw [e, e']
    have : (16.18 : ℝ) ^ 3 * 1.302 ^ 5 ≤ 17.667 ^ 4 := by norm_num
    exact mul_le_mul_of_nonneg_right (this.trans hw4) (by positivity)
  have h7 : (2.3679 * L) ^ 9 ≤ w ^ 9 := by
    calc (2.3679 * L) ^ 9 = ((2.3679 * L) ^ 3) ^ 3 := by ring
      _ ≤ 16.18 ^ 3 * (t ^ 3) ^ 5 := h3.trans h4.le
      _ ≤ 16.18 ^ 3 * (1.302 * w) ^ 5 := by gcongr
      _ ≤ w ^ 9 := h6
  exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by norm_num : (9 : ℕ) ≠ 0)).1 h7

/-- The size hypothesis `l ≥ 4 (log m)² log₂ m / ε`, `ε = 1/10`, in the variables
`t = ℓ^{1/3}`, `s = (log ℓ)^{1/3}`, `M = log m`. -/
theorem size_hyp_of_ell_ge_23 {t s M : ℝ} (ht0 : 2.8438 ≤ t) (hs3 : 3 * log t = s ^ 3) (hs0 : 0 ≤ s)
    (hM1 : 1 ≤ M) (hlogM : log M ≤ t * s ^ 2 + log 2) :
    4 * M ^ 2 * log M / (1 / 10) ≤ exp (t ^ 3) := by
  have he := exp_one_gt_d9
  have l2b := log_two_lt_d9
  have l2a := log_two_gt_d9
  obtain ⟨l10a, l10b⟩ := log_ten_bounds
  have htp : 0 < t := by linarith
  set L := t * s ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  have hlogt : log t ≤ t / exp 1 := log_le_div_exp htp
  have hL3 : L ^ 3 ≤ 1.2181 * t ^ 5 := by
    have hs3' : s ^ 3 ≤ 3 * t / exp 1 := by
      rw [← hs3, show 3 * t / exp 1 = 3 * (t / exp 1) by ring]; linarith
    have he2 : (7.389 : ℝ) ≤ exp 1 ^ 2 := by nlinarith
    have h9 : (s ^ 3) ^ 2 ≤ (3 * t / exp 1) ^ 2 := pow_le_pow_left₀ (by positivity) hs3' 2
    have e1 : L ^ 3 = t ^ 3 * (s ^ 3) ^ 2 := by rw [hL]; ring
    have e2 : (3 * t / exp 1) ^ 2 = 9 * t ^ 2 / exp 1 ^ 2 := by ring
    rw [e1]
    calc t ^ 3 * (s ^ 3) ^ 2 ≤ t ^ 3 * (9 * t ^ 2 / exp 1 ^ 2) := by
          rw [← e2]; exact mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = 9 * t ^ 5 / exp 1 ^ 2 := by ring
      _ ≤ 9 * t ^ 5 / 7.389 := by gcongr
      _ ≤ 1.2181 * t ^ 5 := by
          rw [div_le_iff₀ (by norm_num)]; nlinarith [pow_pos htp 5]
  have hPL := pow_nine_le_of_cube_le ht0 hL0 hL3
  set u := L + log 2 with hu
  have hu0 : 0 < u := by linarith
  have hM0 : 0 < M := by linarith
  have hMu : M ≤ exp u := by rw [← exp_log hM0]; exact exp_le_exp.2 hlogM
  have huexp : u ≤ exp (u / exp 1) := by
    have := log_le_div_exp hu0
    calc u = exp (log u) := (exp_log hu0).symm
      _ ≤ exp (u / exp 1) := exp_le_exp.2 this
  have h40 : (40 : ℝ) ≤ exp 3.689 := by
    have : log (40 : ℝ) ≤ 3.689 := by
      rw [show (40 : ℝ) = 2 ^ 2 * 10 by norm_num, log_mul (by norm_num) (by norm_num),
        log_pow]; push_cast; linarith
    rw [← exp_log (by norm_num : (0 : ℝ) < 40)]; exact exp_le_exp.2 this
  have hinv : u / exp 1 ≤ 0.3679 * u := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_left he.le hu0.le]
  have hexpo : 3.689 + 2 * u + u / exp 1 ≤ t ^ 3 := by linarith
  have hlogM0 : 0 ≤ log M := log_nonneg hM1
  have hA : M ^ 2 ≤ exp u ^ 2 := pow_le_pow_left₀ hM0.le hMu 2
  have hB : log M ≤ exp (u / exp 1) := hlogM.trans (by linarith) |>.trans huexp
  calc 4 * M ^ 2 * log M / (1 / 10) = 40 * (M ^ 2 * log M) := by ring
    _ ≤ exp 3.689 * (exp u ^ 2 * exp (u / exp 1)) :=
        mul_le_mul h40 (mul_le_mul hA hB hlogM0 (by positivity)) (by positivity) (by positivity)
    _ = exp (3.689 + 2 * u + u / exp 1) := by
        rw [sq, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    _ ≤ exp (t ^ 3) := exp_le_exp.2 hexpo

/-- The hypothesis `N ≥ 2`: `M ≥ 2 (1 + ℓ + 2 log M)` for `M ≥ t⁴`, `ℓ = t³`. -/
theorem nodeCount_hyp_of_ell_ge_23 {t M : ℝ} (ht0 : 2.8438 ≤ t) (hMlo : t ^ 4 ≤ M) :
    2 * (1 + t ^ 3 + 2 * log M) ≤ M := by
  have htp : 0 < t := by linarith
  have ht4b : (65 : ℝ) ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht0 4]
  have hM0 : 0 < M := by linarith
  have hmono : 4 * log M ≤ M - t ^ 4 + 16 * log t := by
    have h1 : log (M / t ^ 4) ≤ M / t ^ 4 - 1 := log_le_sub_one_of_pos (by positivity)
    rw [log_div hM0.ne' (by positivity), log_pow] at h1
    have h2 : 4 * (M / t ^ 4 - 1) ≤ M - t ^ 4 := by
      rw [div_sub_one (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    push_cast at h1
    linarith
  have hlt0 : log (2.8438 : ℝ) ≤ 1.05 := by
    rw [log_le_iff_le_exp (by norm_num), show (1.05 : ℝ) = 1 + 0.05 by norm_num, exp_add]
    have := add_one_le_exp (0.05 : ℝ)
    have := exp_one_gt_d9
    nlinarith
  have hlogt : log t ≤ 5 / 100 + t / 2.8438 := by
    have h1 : log (t / 2.8438) ≤ t / 2.8438 - 1 := log_le_sub_one_of_pos (by positivity)
    rw [log_div (by linarith) (by norm_num)] at h1
    linarith
  have := nodeCount_poly_nonneg ht0
  linarith

/-- **Theorem A's hypotheses on range III for `ℓ ≥ 23`**. -/
theorem theoremA_hyps_of_ell_ge_23 {h x : ℕ} (hℓ : 23 ≤ log (h : ℝ)) (hx : h < x)
    (hlo : log (h : ℝ) ^ ((4 : ℝ) / 3) ≤ log ((x - 1 : ℕ) : ℝ))
    (hhi : log (log ((x - 1 : ℕ) : ℝ)) ≤
      log (h : ℝ) ^ ((1 : ℝ) / 3) * log (log (h : ℝ)) ^ ((2 : ℝ) / 3)) :
    16 ≤ x + h - 1 ∧ 2 ≤ h ∧ h < x + h - 1 ∧
      4 * log ((x + h - 1 : ℕ) : ℝ) ^ 2 * log (log ((x + h - 1 : ℕ) : ℝ)) / (1 / 10) ≤
        (h : ℝ) ∧ 2 ≤ nodeCount (x + h - 1) h := by
  set ℓ := log (h : ℝ) with hℓdef
  have hpos : (0 : ℝ) < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0] at hℓdef; simp at hℓdef; linarith
    · exact_mod_cast h0
  have hH : (h : ℝ) = exp ℓ := (exp_log hpos).symm
  have hh24 : (24 : ℝ) ≤ h := by rw [hH]; linarith [add_one_le_exp ℓ]
  have hh24' : 24 ≤ h := by exact_mod_cast hh24
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hlogℓ : 0 < log ℓ := log_pos (by linarith)
  set t := ℓ ^ ((1 : ℝ) / 3) with htdef
  set s := log ℓ ^ ((1 : ℝ) / 3) with hsdef
  have ht3 : ℓ = t ^ 3 := by rw [htdef, rpow_third_pow hℓ0]; norm_num
  have ht4 : ℓ ^ ((4 : ℝ) / 3) = t ^ 4 := by rw [htdef, rpow_third_pow hℓ0]; norm_num
  have hs2 : log ℓ ^ ((2 : ℝ) / 3) = s ^ 2 := by
    rw [hsdef, rpow_third_pow hlogℓ.le]; norm_num
  have hs3 : log ℓ = s ^ 3 := by rw [hsdef, rpow_third_pow hlogℓ.le]; norm_num
  have ht0 : 2.8438 ≤ t := by
    have : (2.8438 : ℝ) ^ 3 ≤ t ^ 3 := by rw [← ht3]; norm_num; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (rpow_nonneg hℓ0 _)
      (by norm_num : (3 : ℕ) ≠ 0)).1 this
  have hlt : 3 * log t = s ^ 3 := by rw [← hs3, ht3, log_pow]; push_cast; ring
  rw [ht4] at hlo
  rw [hs2] at hhi
  have hXh : (h : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : h ≤ x - 1)
  have hmX : ((x - 1 : ℕ) : ℝ) ≤ ((x + h - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : x - 1 ≤ x + h - 1)
  have hm2X : ((x + h - 1 : ℕ) : ℝ) ≤ 2 * ((x - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : x + h - 1 ≤ 2 * (x - 1))
  have hX0 : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by linarith
  have ht4b : (65 : ℝ) ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht0 4]
  set M := log ((x + h - 1 : ℕ) : ℝ) with hM
  have hMlo : t ^ 4 ≤ M := hlo.trans (log_le_log hX0 hmX)
  have hM0 : 0 < M := by linarith
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · have hlogM : log M ≤ t * s ^ 2 + log 2 := by
      have h1 : M ≤ 2 * log ((x - 1 : ℕ) : ℝ) := by
        have := log_le_log (by linarith) hm2X
        rw [log_mul (by norm_num) hX0.ne'] at this
        linarith [log_two_le_one]
      have h2 : log M ≤ log (2 * log ((x - 1 : ℕ) : ℝ)) := log_le_log hM0 h1
      rw [log_mul (by norm_num) (by linarith)] at h2
      linarith
    have := size_hyp_of_ell_ge_23 ht0 hlt (rpow_nonneg hlogℓ.le _) (by linarith) hlogM
    rw [hH, ht3]; exact this
  · unfold nodeCount logLogRatio
    apply Nat.le_floor
    have hℓ0' : 0 < log (h : ℝ) := by linarith
    have hlogM0 : 0 ≤ log M := log_nonneg (by linarith)
    rw [← hM, show 1 + (1 + 2 * (log M / log (h : ℝ))) * log (h : ℝ) =
      1 + log (h : ℝ) + 2 * log M by field_simp; ring, le_div_iff₀ (by positivity), ← hℓdef,
      ht3]
    have := nodeCount_hyp_of_ell_ge_23 ht0 hMlo
    push_cast
    linarith

end LargePrimeGaps
