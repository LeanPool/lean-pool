/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section4.TheoremA

/-!
# Corollary 1.3: Theorem A in asymptotic form

`blockLargestPrime_asymp_lower_bound`: if `log l ≥ 60`, `log l ≥ 5 log₂ m` and `l ≤ m^{1/3}`, then
`P(B) ≥ c₀ min (l log m, l (log l)^{3/2} / (log₂ m)^{1/2})` with `c₀ = 1/(60 log 4)`.

Deduced from Theorem A with `ε = 1/10`. `theoremA_hyps_of_asymp_range` checks the hypotheses of
Theorem A; the proof bounds `Ξ = 4β + 1/log l + (2Λ/log l)^{1/2}` by `9 r`, `r = (log₂ m / log
l)^{1/2}`, in place of the paper's `(5 + √12) r`.
-/

@[expose] public section

namespace LargePrimeGaps

open Real

/-- The hypotheses of Theorem A hold in the range of Corollary 1.3. -/
theorem theoremA_hyps_of_asymp_range {m l : ℕ} (hℓ : 60 ≤ log (l : ℝ))
    (hβ : 5 * log (log (m : ℝ)) ≤ log l)
    (hml : (l : ℝ) ^ 3 ≤ m) :
    16 ≤ m ∧ 2 ≤ l ∧ l < m ∧ 4 * log m ^ 2 * log (log m) / (1 / 10) ≤ l ∧
      2 ≤ nodeCount m l := by
  obtain ⟨l10a, l10b⟩ := log_ten_bounds
  have l2b := log_two_lt_d9
  set ℓ := log (l : ℝ) with hℓdef
  set L := log (m : ℝ) with hLdef
  have hl0 : (0 : ℝ) < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, Nat.cast_zero, log_zero] at hℓdef; linarith
    · exact_mod_cast h
  have hlexp : (l : ℝ) = exp ℓ := (exp_log hl0).symm
  have hl61 : (61 : ℝ) ≤ l := by rw [hlexp]; linarith [add_one_le_exp ℓ]
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hml
  have hL3 : 3 * ℓ ≤ L := by
    have := log_le_log (by positivity) hml
    rw [log_pow] at this; push_cast at this; linarith
  have hL0 : 0 < L := by linarith
  have hu5 : 5 ≤ log L := by
    rw [le_log_iff_exp_le hL0]
    have he : exp (5 : ℝ) ≤ 180 := by
      have := exp_one_lt_d9
      have e5 : exp (5 : ℝ) = exp 1 ^ 5 := by rw [← exp_natCast_mul]; norm_num
      rw [e5]
      calc exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := pow_le_pow_left₀ (exp_pos 1).le this.le 5
        _ ≤ 180 := by norm_num
    linarith
  have hl3 : (61 : ℝ) ^ 3 ≤ (l : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hl61 3
  have hll : (l : ℝ) < l ^ 3 := by
    have h1 : (1 : ℝ) < l * l := by nlinarith
    have := mul_lt_mul_of_pos_left h1 hl0
    rw [mul_one] at this
    calc (l : ℝ) < l * (l * l) := this
      _ = l ^ 3 := by ring
  refine ⟨by exact_mod_cast (show (16 : ℝ) ≤ m by norm_num at hl3; linarith),
    by exact_mod_cast (show (2 : ℝ) ≤ l by linarith),
    by exact_mod_cast (show (l : ℝ) < m by linarith), ?_, ?_⟩
  · -- `40 L² log L ≤ l`, by `log 40 + 2 log L + log log L ≤ log 40 + 3 log L ≤ ℓ`
    have hlu : log (log L) ≤ log L := by
      have := log_le_sub_one_of_pos (show 0 < log L by linarith); linarith
    have h40 : log (40 : ℝ) ≤ 3.7 := by
      rw [show (40 : ℝ) = 2 ^ 2 * 10 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
      push_cast; linarith
    have e : 4 * L ^ 2 * log L / (1 / 10) = exp (log 40 + 2 * log L + log (log L)) := by
      rw [exp_add, exp_add, exp_log (by norm_num), show 2 * log L = log L + log L by ring,
        exp_add, exp_log hL0, exp_log (by linarith)]
      ring
    rw [e, hlexp]
    exact exp_le_exp.2 (by linarith)
  · unfold nodeCount logLogRatio
    apply Nat.le_floor
    rw [← hℓdef, ← hLdef]
    have hℓ0 : 0 < ℓ := by linarith
    have e : 1 + (1 + 2 * (log L / ℓ)) * ℓ = 1 + ℓ + 2 * log L := by field_simp; ring
    rw [e, le_div_iff₀ (by linarith)]
    push_cast
    linarith

/-- **Corollary 1.3**: `P(B) ≥ c₀ min(l log m, l (log l)^{3/2}/(log₂ m)^{1/2})` for
`log l ≥ 60`, `log l ≥ 5 log₂ m`, `l ≤ m^{1/3}`, with `c₀ = 1/(60 log 4)`. -/
theorem blockLargestPrime_asymp_lower_bound : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m l : ℕ, 60 ≤ log (l : ℝ) →
    5 * log (log (m : ℝ)) ≤ log l → (l : ℝ) ^ 3 ≤ m →
    c₀ * min (l * log m) (l * log l ^ ((3 : ℝ) / 2) / √(log (log m))) ≤ blockLargestPrime m l := by
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  refine ⟨1 / (60 * log 4), by positivity, fun m l hℓ hβ hml => ?_⟩
  obtain ⟨hm16, hl2, hlm, hsize, hN⟩ := theoremA_hyps_of_asymp_range hℓ hβ hml
  obtain ⟨hJ, hP⟩ := blockLargestPrime_lower_bound (by norm_num) (by norm_num) hm16 hl2 hlm hsize hN
  obtain ⟨-, -, -, -, -, -, -, hNK, -, -, -⟩ :=
    theoremA_preliminary_bounds (by norm_num) (by norm_num) hm16 hl2 hsize hN
  obtain ⟨l10a, l10b⟩ := log_ten_bounds
  have l2b := log_two_lt_d9
  set ℓ := log (l : ℝ) with hℓdef
  set L := log (m : ℝ) with hLdef
  set u := log L with hudef
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hℓ0 : 0 < ℓ := by linarith
  have hL3 : 3 * ℓ ≤ L := by
    have := log_le_log (by positivity) hml
    rw [log_pow] at this; push_cast at this; linarith
  have hL0 : 0 < L := by linarith
  have hu1 : 1 ≤ u := by
    rw [hudef, le_log_iff_exp_le hL0]
    have := exp_one_lt_d9
    linarith
  set K := logRatio m l with hKdef
  have hKL : K = L / ℓ := rfl
  have hK3 : 3 ≤ K := by rw [hKL, le_div_iff₀ hℓ0]; linarith
  -- `r = (log₂ m/log l)^{1/2}` controls every term of `Ξ`
  set r := √(u / ℓ) with hrdef
  have hr2 : r ^ 2 = u / ℓ := sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr1 : r ≤ 1 := by
    rw [hrdef, sqrt_le_one, div_le_one hℓ0]; linarith
  have hβr : logLogRatio m l ≤ r := by
    have : logLogRatio m l = r ^ 2 := by rw [hr2]; rfl
    rw [this]; nlinarith
  have h1r : 1 / ℓ ≤ r := by
    have : 1 / ℓ ≤ u / ℓ := div_le_div_of_nonneg_right hu1 hℓ0.le
    nlinarith
  have hΛ : lambdaParam m (1 / 10) ≤ 6 * u := by
    unfold lambdaParam
    rw [← hLdef, show 2 * exp 2 * L / (1 / 10) = 20 * exp 2 * L by ring,
      log_mul (by positivity) hL0.ne', log_mul (by norm_num) (exp_pos 2).ne', log_exp,
      show (20 : ℝ) = 2 * 10 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith
  have hsq : √(2 * lambdaParam m (1 / 10) / ℓ) ≤ 3.47 * r := by
    rw [← sqrt_sq (by positivity : 0 ≤ 3.47 * r)]
    apply sqrt_le_sqrt
    rw [mul_pow, hr2]
    have : 2 * lambdaParam m (1 / 10) / ℓ ≤ 12.0409 * u / ℓ :=
      div_le_div_of_nonneg_right (by linarith) hℓ0.le
    calc 2 * lambdaParam m (1 / 10) / ℓ ≤ 12.0409 * u / ℓ := this
      _ = 3.47 ^ 2 * (u / ℓ) := by ring
  have hJ' : (exponentCutoff m l (1 / 10) : ℝ) ≤ 6 + K * (9 * r) := by
    refine hJ.trans ?_
    have : 4 * logLogRatio m l + 1 / ℓ + √(2 * lambdaParam m (1 / 10) / ℓ) ≤ 9 * r := by
      linarith
    have hK0 : 0 ≤ K := by linarith
    nlinarith
  -- `J* ≥ 2 > 0`
  have hJ0 : (0 : ℝ) < exponentCutoff m l (1 / 10) := by
    unfold exponentCutoff
    have h2K : 0 ≤ log (2 * K) := log_nonneg (by linarith)
    have hK0 : 0 ≤ K := by linarith
    have hX : 0 < (logRatio m l - nodeCount m l) + 2 +
        2 * logRatio m l * log (2 * logRatio m l) / log l +
        √((2 * logRatio m l ^ 2 * lambdaParam m (1 / 10) + 4) / log l) := by
      have : 0 ≤ 2 * K * log (2 * K) / ℓ := by positivity
      have := sqrt_nonneg ((2 * K ^ 2 * lambdaParam m (1 / 10) + 4) / ℓ)
      linarith
    exact lt_of_lt_of_le hX (Nat.le_ceil _)
  -- the factor `0.7 − 1/K − 4/log l ≥ 0.3`
  have hfac : 3 / 10 ≤ 1 - 3 * (1 / 10) - 1 / K - 4 / ℓ := by
    have : 1 / K ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hK3
    have : 4 / ℓ ≤ 4 / 60 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hℓ
    linarith
  -- `l log m/(K r) = l (log l)^{3/2}/(log₂ m)^{1/2}`
  set a := (l : ℝ) * L with hadef
  set b := (l : ℝ) * ℓ ^ ((3 : ℝ) / 2) / √u with hbdef
  have hab : K * r * b = a := by
    have h32 : ℓ ^ ((3 : ℝ) / 2) = ℓ * √ℓ := by
      rw [sqrt_eq_rpow, ← rpow_one_add' hℓ0.le (by norm_num)]; norm_num
    have hrr : r = √u / √ℓ := by rw [hrdef, sqrt_div' _ hℓ0.le]
    have : 0 < √u := sqrt_pos.2 (by linarith)
    have : 0 < √ℓ := sqrt_pos.2 hℓ0
    rw [hKL, hrr, hbdef, h32, hadef]
    field_simp
  set M := min a b
  have hM1 : M ≤ a := min_le_left _ _
  have hM2 : M ≤ b := min_le_right _ _
  have hb0 : 0 ≤ b := by positivity
  have hM0 : 0 ≤ M := le_min (by positivity) hb0
  have hKr : 0 ≤ K * r := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hMa : M * (6 + K * (9 * r)) ≤ 18 * a := by
    have h1 : K * r * M ≤ K * r * b := mul_le_mul_of_nonneg_left hM2 hKr
    have e : M * (6 + K * (9 * r)) = 6 * M + 9 * (K * r * M) := by ring
    rw [e]; linarith
  -- assemble
  have hD : 0 < (6 + K * (9 * r)) * log 4 := by positivity
  have hstep : 3 / 10 * a / ((6 + K * (9 * r)) * log 4) ≤
      (1 - 3 * (1 / 10) - 1 / K - 4 / ℓ) * l * L /
        (exponentCutoff m l (1 / 10) * log 4) := by
    rw [mul_assoc _ (l : ℝ) L]
    exact div_le_div₀ (mul_nonneg (by linarith) ha0) (mul_le_mul_of_nonneg_right hfac ha0)
      (by positivity) (mul_le_mul_of_nonneg_right hJ' hL4.le)
  have hc : 1 / (60 * log 4) * M ≤ 3 / 10 * a / ((6 + K * (9 * r)) * log 4) := by
    rw [show 1 / (60 * log 4) * M = M / (60 * log 4) by ring, div_le_div_iff₀ (by positivity) hD]
    calc M * ((6 + K * (9 * r)) * log 4) = (M * (6 + K * (9 * r))) * log 4 := by ring
      _ ≤ (18 * a) * log 4 := mul_le_mul_of_nonneg_right hMa hL4.le
      _ = 3 / 10 * a * (60 * log 4) := by ring
  exact (hc.trans hstep).trans hP.le

end LargePrimeGaps
