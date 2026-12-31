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
public import LeanPool.LargePrimeGaps.Section4.Theorem41

/-!
# Theorem A

For `0 < ε ≤ 1/10` and integers `m ≥ 16`, `2 ≤ l < m`, with `K`, `β`, `N`, `Λ`, `J*` as in
`Defs.lean`: if `l ≥ 4 (log m)² log₂ m / ε` and `N ≥ 2`, then (`blockLargestPrime_lower_bound`)

* `J* ≤ 6 + K (4β + 1/log l + (2Λ / log l) ^ (1/2))`, and
* `P(B) > (1 - 3ε - 1/K - 4/log l) l log m / (J* log 4)`.

The proof follows the paper: `theoremA_preliminary_bounds` (the preliminaries), `theoremA_nv_star`
(condition (NV*)), `log_vandermondeLowerFactor_ge` (the size of `Z_κ`), `spacing_term_le` (the
spacing), Theorem 4.1 for the count, and Proposition 2.3 for the conclusion; `exponentCutoff_le` is
the bound for `J*`.

One deviation: in the case `λ < 1` the paper invokes the Sylvester–Schur theorem. Here the claimed
bound is nontrivial only when `1 - 1/K - 4/log l > 0`, and then Proposition 2.3 with `Y = l`
(where every `N_κ^{≤ l}` vanishes) gives `P(B) > l` directly.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real Chebyshev

/-- `log x ≤ x / e`. -/
theorem log_le_div_exp {x : ℝ} (hx : 0 < x) : log x ≤ x / exp 1 := by
  have := log_le_sub_one_of_pos (show 0 < x / exp 1 by positivity)
  rw [log_div hx.ne' (exp_pos 1).ne', log_exp] at this
  linarith

/-- `√(a + b) ≤ √a + √b`. -/
theorem sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [sqrt_le_left (by positivity)]
  have h1 := sq_sqrt ha
  have h2 := sq_sqrt hb
  nlinarith [sqrt_nonneg a, sqrt_nonneg b]

/-- The superfactorial part of the spacing step, in the form
`n ≤ e² sf(n) ^ (2 / (n (n + 1)))`. -/
theorem le_exp_two_mul_superfactorial_rpow {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ exp 2 * (superfactorial n : ℝ) ^ ((2 : ℝ) / (n * (n + 1))) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsf : (0 : ℝ) < superfactorial n := by exact_mod_cast superfactorial_pos n
  have ha : (0 : ℝ) < 2 / (n * (n + 1)) := by positivity
  have hlog := log_superfactorial_ge hn
  have hlogn := log_le_div_exp (show (0 : ℝ) < n by linarith)
  have he := exp_one_gt_d9
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (exp_pos 2).ne'
    (by positivity), log_exp, log_rpow hsf]
  -- `log n ≤ 2 + (2 / (n (n+1))) (n²/2 log n - 3n²/4)`
  have hkey : log (n : ℝ) ≤ 2 + 2 / (n * (n + 1)) * ((n : ℝ) ^ 2 / 2 * log n - 3 / 4 * n ^ 2) := by
    have e1 : 2 / ((n : ℝ) * (n + 1)) * ((n : ℝ) ^ 2 / 2 * log n - 3 / 4 * n ^ 2) =
        n / (n + 1) * log n - 3 * n / (2 * (n + 1)) := by
      field_simp
      ring
    rw [e1]
    have hlogn' : log (n : ℝ) ≤ (n + 4) / 2 := by
      have : (n : ℝ) / exp 1 ≤ n / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num)
        (by linarith)
      linarith
    rw [← sub_nonneg]
    have e2 : 2 + (n / (n + 1) * log (n : ℝ) - 3 * n / (2 * (n + 1))) - log n =
        ((n + 4) / 2 - log n) / (n + 1) := by
      field_simp
      ring
    rw [e2]
    exact div_nonneg (by linarith) (by linarith)
  exact hkey.trans (by gcongr)

/-- The preliminaries of the proof of Theorem A. -/
theorem theoremA_preliminary_bounds {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) {m l : ℕ}
    (hm : 16 ≤ m) (hl2 : 2 ≤ l) (hl : 4 * log m ^ 2 * log (log m) / ε ≤ l)
    (hN : 2 ≤ nodeCount m l) :
    1 < log (log m) ∧ 2 * log (log m) + log 40 ≤ log l ∧ 0 < logLogRatio m l ∧
      logLogRatio m l ≤ 1 / 2 ∧ 2 < log l ∧ log m ≤ l ∧ 2 < logRatio m l ∧
      (nodeCount m l : ℝ) ≤ logRatio m l ∧ 2 * logRatio m l ≤ log m ∧
      (nodeCount m l : ℝ) * (1 + (1 + 2 * logLogRatio m l) * log l) ≤ log m ∧
      4 * log m ^ 2 * log (log m) ≤ ε * l := by
  set L := log (m : ℝ) with hLdef
  set ℓ := log (l : ℝ) with hℓdef
  have hl2' := log_two_gt_d9
  have he := exp_one_lt_d9
  have he' := exp_one_gt_d9
  have hL16 : log 16 ≤ L := log_le_log (by norm_num) (by exact_mod_cast hm)
  have h16 : log (16 : ℝ) = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  have hLe : exp 1 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hL2 : 1 < log L := by rw [lt_log_iff_exp_lt (by linarith)]; exact hLe
  have hεl : 4 * L ^ 2 * log L ≤ ε * l := by
    rw [div_le_iff₀ hε0] at hl; linarith
  have h40 : 40 * L ^ 2 * log L ≤ l := by
    have : 40 * ε ≤ 4 := by linarith
    have hp : 0 ≤ L ^ 2 * log L := by positivity
    nlinarith
  have hlR : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlog40 : 2 < log (40 : ℝ) := by
    rw [lt_log_iff_exp_lt (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith
  have hℓ : 2 * log L + log 40 ≤ ℓ := by
    have h1 : log (40 * L ^ 2 * log L) ≤ ℓ := log_le_log (by positivity) h40
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_pow] at h1
    have : 0 < log (log L) := log_pos hL2
    push_cast at h1
    linarith
  have hℓ2 : 2 < ℓ := by linarith
  have hβ0 : 0 < logLogRatio m l := div_pos (by linarith) (by linarith)
  have hβ : logLogRatio m l ≤ 1 / 2 := by
    rw [logLogRatio, div_le_iff₀ (by linarith)]; linarith
  have hLl : L ≤ l := by
    have : L ≤ 40 * L ^ 2 * log L := by nlinarith
    linarith
  have hD : 0 < 1 + (1 + 2 * logLogRatio m l) * ℓ := by positivity
  have hND : (nodeCount m l : ℝ) * (1 + (1 + 2 * logLogRatio m l) * ℓ) ≤ L := by
    rw [← le_div_iff₀ hD]
    exact Nat.floor_le (div_nonneg (by linarith) hD.le)
  have hNR : (2 : ℝ) ≤ nodeCount m l := by exact_mod_cast hN
  have hK : 2 < logRatio m l := by
    rw [logRatio, lt_div_iff₀ (by linarith)]
    nlinarith
  have hNK : (nodeCount m l : ℝ) ≤ logRatio m l := by
    rw [logRatio, le_div_iff₀ (by linarith)]
    nlinarith
  have h2K : 2 * logRatio m l ≤ L := by
    rw [logRatio, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  exact ⟨hL2, hℓ, hβ0, hβ, hℓ2, hLl, hK, hNK, h2K, hND, hεl⟩

/-- **The bound for `J*`**. -/
theorem exponentCutoff_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) {m l : ℕ}
    (hm : 16 ≤ m) (hl2 : 2 ≤ l)
    (hl : 4 * log m ^ 2 * log (log m) / ε ≤ l) (hN : 2 ≤ nodeCount m l) :
    (exponentCutoff m l ε : ℝ) ≤
      6 + logRatio m l * (4 * logLogRatio m l + 1 / log l + √(2 * lambdaParam m ε / log l)) := by
  obtain ⟨hL2, -, hβ0, -, hℓ2, -, hK, hNK, h2K, -, -⟩ :=
      theoremA_preliminary_bounds hε0 hε hm hl2 hl hN
  set L := log (m : ℝ)
  set ℓ := log (l : ℝ)
  set K := logRatio m l
  set β := logLogRatio m l
  set N := nodeCount m l
  set Λ := lambdaParam m ε
  have hℓ0 : 0 < ℓ := by linarith
  have hD : 0 < 1 + (1 + 2 * β) * ℓ := by positivity
  have hΛ : 0 < Λ := by
    unfold Λ lambdaParam
    refine log_pos ?_
    rw [lt_div_iff₀ hε0]
    have : 1 < exp 2 := one_lt_exp_iff.2 (by norm_num)
    have : 1 < L := by
      by_contra h
      have : log L ≤ 0 := log_nonpos (by
        have : 0 ≤ L := log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
        linarith) (not_lt.1 h)
      linarith
    nlinarith
  -- `s ≤ K (2β + 1/ℓ) + 1`
  have hs : K - N ≤ K * (2 * β + 1 / ℓ) + 1 := by
    have h1 : L / (1 + (1 + 2 * β) * ℓ) < N + 1 := Nat.lt_floor_add_one _
    have hKL : L = K * ℓ := (div_mul_cancel₀ (log (m : ℝ)) hℓ0.ne').symm
    have h2 : K - L / (1 + (1 + 2 * β) * ℓ) ≤ K * (2 * β + 1 / ℓ) := by
      rw [hKL]
      have hK0 : 0 < K := by linarith
      rw [show K - K * ℓ / (1 + (1 + 2 * β) * ℓ) = K * ((1 + 2 * β * ℓ) / (1 + (1 + 2 * β) * ℓ))
        by field_simp; ring]
      refine mul_le_mul_of_nonneg_left ?_ hK0.le
      rw [div_le_iff₀ hD]
      have e : (2 * β + 1 / ℓ) * (1 + (1 + 2 * β) * ℓ) =
          (1 + 2 * β * ℓ) + (2 * β + 1 / ℓ) * (1 + 2 * β * ℓ) := by field_simp; ring
      rw [e]
      have : 0 ≤ (2 * β + 1 / ℓ) * (1 + 2 * β * ℓ) := by positivity
      linarith
    linarith
  -- `2K log(2K)/ℓ ≤ 2Kβ`
  have hlog2K : 2 * K * log (2 * K) / ℓ ≤ 2 * K * β := by
    rw [div_le_iff₀ hℓ0]
    have : log (2 * K) ≤ log L := log_le_log (by linarith) h2K
    have hβℓ : β * ℓ = log L := div_mul_cancel₀ _ hℓ0.ne'
    nlinarith
  -- `√((2K²Λ + 4)/ℓ) ≤ K √(2Λ/ℓ) + 2`
  have hsq : √((2 * K ^ 2 * Λ + 4) / ℓ) ≤ K * √(2 * Λ / ℓ) + 2 := by
    rw [add_div]
    refine (sqrt_add_le' (by positivity) (by positivity)).trans ?_
    have h1 : √(2 * K ^ 2 * Λ / ℓ) = K * √(2 * Λ / ℓ) := by
      rw [show 2 * K ^ 2 * Λ / ℓ = K ^ 2 * (2 * Λ / ℓ) by ring, sqrt_mul (by positivity),
        sqrt_sq (by linarith)]
    have h2 : √(4 / ℓ) ≤ 2 := by
      rw [sqrt_le_left (by norm_num), div_le_iff₀ hℓ0]
      linarith
    linarith
  have hX0 : 0 ≤ (K - N) + 2 + 2 * K * log (2 * K) / ℓ + √((2 * K ^ 2 * Λ + 4) / ℓ) := by
    have : 0 ≤ log (2 * K) := log_nonneg (by linarith)
    have : 0 ≤ 2 * K * log (2 * K) / ℓ := by positivity
    have : 0 ≤ √((2 * K ^ 2 * Λ + 4) / ℓ) := sqrt_nonneg _
    linarith
  have hceil := Nat.ceil_lt_add_one hX0
  have hJ : (exponentCutoff m l ε : ℝ) < (K - N) + 2 + 2 * K * log (2 * K) / ℓ +
      √((2 * K ^ 2 * Λ + 4) / ℓ) + 1 := hceil
  nlinarith

/-- Condition (NV*) in the proof of Theorem A. -/
theorem theoremA_nv_star {m l r0 r1 : ℕ} {Y β : ℝ} (hl : 2 ≤ l) (hm : 1 ≤ m) (hr0 : 1 ≤ r0)
    (hr1 : 1 ≤ r1) (hY : (l : ℝ) ≤ Y) (hlogY : log Y ≤ (1 + β) * log l) (hβ : 0 ≤ β)
    (hNL : log ((r0 + r1 : ℕ) : ℝ) ≤ β * log l)
    (hND : ((r0 + r1 : ℕ) : ℝ) * (1 + (1 + 2 * β) * log l) ≤ log m) :
    (1 + exp r0) * r1 * ((r0 + r1 : ℕ) : ℝ) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) *
      ((l : ℝ) - 1) * Y ^ (r0 + r1 - 1) < m := by
  set N : ℕ := r0 + r1 with hN
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hℓ : 0 < log (l : ℝ) := log_pos (by linarith)
  have hY0 : 0 < Y := by linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hr1N : (r1 : ℝ) ≤ N := by exact_mod_cast (show r1 ≤ N by omega)
  have hl2 := log_two_lt_d9
  -- the factors
  have hA : 1 + exp (r0 : ℝ) ≤ exp ((r0 : ℝ) + log 2) := by
    rw [exp_add, exp_log (by norm_num)]
    have : 1 ≤ exp (r0 : ℝ) := one_le_exp (Nat.cast_nonneg _)
    linarith
  have hB : (r1 : ℝ) * N * ((N - 1 : ℕ) : ℝ) ^ (r1 - 1) ≤ exp (N * (β * log l)) := by
    have h1 : (r1 : ℝ) * N * ((N - 1 : ℕ) : ℝ) ^ (r1 - 1) ≤ (N : ℝ) ^ N := by
      calc (r1 : ℝ) * N * ((N - 1 : ℕ) : ℝ) ^ (r1 - 1) ≤ N * N * (N : ℝ) ^ (r1 - 1) := by
            gcongr
            omega
        _ = (N : ℝ) ^ (r1 + 1) := by
            rw [show r1 + 1 = (r1 - 1) + 1 + 1 by omega, pow_succ, pow_succ]; ring
        _ ≤ (N : ℝ) ^ N := pow_le_pow_right₀ hNR (by omega)
    refine h1.trans ?_
    rw [show (N : ℝ) ^ N = exp (N * log N) by
      rw [exp_natCast_mul, exp_log (show (0 : ℝ) < N by linarith)]]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hNL (by linarith))
  have hC : (l : ℝ) - 1 ≤ exp (log l) := by rw [exp_log (by linarith)]; linarith
  have hD : Y ^ (N - 1) ≤ exp (((N : ℝ) - 1) * ((1 + β) * log l)) := by
    rw [show Y ^ (N - 1) = exp (((N - 1 : ℕ) : ℝ) * log Y) by rw [exp_natCast_mul, exp_log hY0],
      hN1]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hlogY (by linarith))
  have hmR : (m : ℝ) = exp (log m) := (exp_log (by exact_mod_cast (show 0 < m by omega))).symm
  have hr0N : (r0 : ℝ) ≤ N - 1 := by
    have : ((r0 + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show r0 + 1 ≤ N by omega)
    push_cast at this; linarith
  calc (1 + exp (r0 : ℝ)) * r1 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) ^ (r1 - 1) * ((l : ℝ) - 1) *
        Y ^ (N - 1)
      = (1 + exp (r0 : ℝ)) * ((r1 : ℝ) * N * ((N - 1 : ℕ) : ℝ) ^ (r1 - 1)) * ((l : ℝ) - 1) *
          Y ^ (N - 1) := by ring
    _ ≤ exp ((r0 : ℝ) + log 2) * exp (N * (β * log l)) * exp (log l) *
          exp (((N : ℝ) - 1) * ((1 + β) * log l)) := by
        have : 0 ≤ (l : ℝ) - 1 := by linarith
        gcongr
    _ = exp ((r0 : ℝ) + log 2 + N * (β * log l) + log l +
          ((N : ℝ) - 1) * ((1 + β) * log l)) := by rw [← exp_add, ← exp_add, ← exp_add]
    _ < exp (log m) := by
        refine exp_lt_exp.2 ?_
        have : 0 ≤ β * log l := by positivity
        nlinarith
    _ = m := hmR.symm

/-- `Π ≤ (2K) ^ (r₀ r₁)` when `κ + r₀ ≤ 2K`. -/
theorem piProd_le {κ r0 r1 : ℕ} {K : ℝ} (hr1κ : r1 ≤ κ) (h : (κ : ℝ) + r0 ≤ 2 * K) :
    (piProd κ r0 r1 : ℝ) ≤ (2 * K) ^ (r0 * r1) := by
  have hc : (2 * K) ^ (r0 * r1) = ∏ _α ∈ range r0, ∏ _γ ∈ range r1, (2 * K) := by
    simp only [prod_const, card_range, ← pow_mul, mul_comm]
  have hK : 0 ≤ 2 * K := le_trans (by positivity) h
  rw [hc, piProd, Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun α hα => ?_
  rw [Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun γ hγ => ?_
  rw [mem_range] at hα hγ
  have : ((κ + α - γ : ℕ) : ℝ) ≤ (κ : ℝ) + r0 := by
    have : κ + α - γ ≤ κ + r0 := by omega
    exact_mod_cast this
  linarith

/-- **Size of `Z_κ`**: `log Z_κ ≥ K² Λ / 2`. -/
theorem log_vandermondeLowerFactor_ge {m l κ r0 r1 : ℕ} {K s ξ Λ : ℝ} (hl : 2 ≤ l) (hm : 1 ≤ m)
    (hr1κ : r1 ≤ κ)
    (hK2 : 2 < K) (hL : log m = K * log l) (hKN : K = r0 + r1 + s)
    (hξ : ξ = κ - s) (hr1ξ : (r1 : ℝ) ≤ ξ / 2) (hr1ξ' : ξ / 2 - 1 < r1) (hr0K : (r0 : ℝ) ≤ K)
    (hκK : (κ : ℝ) < K)
    (hξbig : 2 + 2 * K * log (2 * K) / log l + √((2 * K ^ 2 * Λ + 4) / log l) < ξ) :
    K ^ 2 * Λ / 2 ≤ log (vandermondeLowerFactor m l κ r0 r1) := by
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hℓ : 0 < log (l : ℝ) := log_pos (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hPi : (0 : ℝ) < piProd κ r0 r1 := by exact_mod_cast piProd_pos hr1κ
  have hPile := piProd_le (r0 := r0) hr1κ (show (κ : ℝ) + r0 ≤ 2 * K by linarith)
  have hlog2K : 0 ≤ log (2 * K) := log_nonneg (by linarith)
  have hlogPi : log (piProd κ r0 r1 : ℝ) ≤ (r0 * r1 : ℝ) * log (2 * K) := by
    have := log_le_log hPi hPile
    rw [log_pow] at this
    push_cast at this
    exact this
  have hlogZ : log (vandermondeLowerFactor m l κ r0 r1) = ((r1 * (κ + r0) : ℕ) : ℝ) * log l -
      (log 2 + r1 * log m + log (piProd κ r0 r1 : ℝ)) := by
    unfold vandermondeLowerFactor
    rw [log_div (by positivity) (by positivity), log_pow, log_mul (by positivity) hPi.ne',
      log_mul (by norm_num) (by positivity), log_pow]
  rw [hlogZ, hL]
  push_cast
  set ℓ := log (l : ℝ)
  set η := ξ - 2 - 2 * K * log (2 * K) / ℓ with hη
  have hsq0 : 0 ≤ √((2 * K ^ 2 * Λ + 4) / ℓ) := sqrt_nonneg _
  have hηsq : √((2 * K ^ 2 * Λ + 4) / ℓ) < η := by rw [hη]; linarith
  have hη0 : 0 < η := hsq0.trans_lt hηsq
  have hη2 : (2 * K ^ 2 * Λ + 4) / ℓ < η ^ 2 := (sqrt_lt' hη0).1 hηsq
  have hη2' : 2 * K ^ 2 * Λ + 4 < η ^ 2 * ℓ := (div_lt_iff₀ hℓ).1 hη2
  have hlogK0 : 0 ≤ 2 * K * log (2 * K) / ℓ := by positivity
  have hξη : η ≤ ξ := by rw [hη]; linarith
  have hξ2 : 2 ≤ ξ := by linarith
  have hηℓ : η * ℓ = (ξ - 2) * ℓ - 2 * K * log (2 * K) := by
    rw [hη]; field_simp
  -- `r₁ (ξ - r₁) ≥ ξ (ξ - 2) / 4`
  have hr1q : ξ * (ξ - 2) / 4 ≤ (r1 : ℝ) * (ξ - r1) := by
    have hd : 0 ≤ ξ / 2 - r1 := by linarith
    have hd1 : ξ / 2 - r1 < 1 := by linarith
    have hsq : (ξ / 2 - r1) ^ 2 ≤ 1 := by nlinarith
    have e : (r1 : ℝ) * (ξ - r1) - ξ * (ξ - 2) / 4 = ξ / 2 - (ξ / 2 - r1) ^ 2 := by ring
    linarith
  have hcross : (r0 * r1 : ℝ) * log (2 * K) ≤ K * (ξ / 2) * log (2 * K) := by
    have : (r0 * r1 : ℝ) ≤ K * (ξ / 2) := by
      have h0 : (0 : ℝ) ≤ r1 := Nat.cast_nonneg _
      calc (r0 * r1 : ℝ) ≤ K * r1 := mul_le_mul_of_nonneg_right hr0K h0
        _ ≤ K * (ξ / 2) := mul_le_mul_of_nonneg_left hr1ξ (by linarith)
    exact mul_le_mul_of_nonneg_right this hlog2K
  have e1 : (r1 : ℝ) * (κ + r0) * ℓ - r1 * (K * ℓ) = r1 * (ξ - r1) * ℓ := by
    have : (κ : ℝ) + r0 - K = ξ - r1 := by rw [hξ, hKN]; ring
    calc (r1 : ℝ) * (κ + r0) * ℓ - r1 * (K * ℓ) = r1 * ((κ : ℝ) + r0 - K) * ℓ := by ring
      _ = r1 * (ξ - r1) * ℓ := by rw [this]
  have hl2 := log_two_lt_d9
  have h1 : ξ * (ξ - 2) / 4 * ℓ ≤ (r1 : ℝ) * (ξ - r1) * ℓ :=
    mul_le_mul_of_nonneg_right hr1q hℓ.le
  have h2 : ξ * (ξ - 2) / 4 * ℓ - K * (ξ / 2) * log (2 * K) = ξ / 4 * (η * ℓ) := by
    rw [hηℓ]; ring
  have h3 : η ^ 2 * ℓ / 4 ≤ ξ / 4 * (η * ℓ) := by
    have : η * η ≤ ξ * η := mul_le_mul_of_nonneg_right hξη hη0.le
    have : η * η * (ℓ / 4) ≤ ξ * η * (ℓ / 4) := mul_le_mul_of_nonneg_right this (by positivity)
    calc η ^ 2 * ℓ / 4 = η * η * (ℓ / 4) := by ring
      _ ≤ ξ * η * (ℓ / 4) := this
      _ = ξ / 4 * (η * ℓ) := by ring
  linarith

/-- **Spacing**: `(N - 1) / T₀ ≤ ε / (2 log m)`. -/
theorem spacing_term_le {m l κ r0 r1 : ℕ} {L ε Λ : ℝ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hr1κ : r1 ≤ κ)
    (hN : 2 ≤ r0 + r1) (hL : 0 < L) (hε : 0 < ε) (hΛ : Λ = log (2 * exp 2 * L / ε))
    (hΛ0 : 0 ≤ Λ)
    (hZ : ((r0 + r1 : ℕ) : ℝ) ^ 2 * Λ / 2 ≤ log (vandermondeLowerFactor m l κ r0 r1)) :
    (((r0 + r1 : ℕ) : ℝ) - 1) / spacingThreshold m l κ r0 r1 ≤ ε / (2 * L) := by
  set N : ℕ := r0 + r1 with hNdef
  set n : ℕ := N - 1 with hndef
  have hn1 : 1 ≤ n := by omega
  have hnR : (n : ℝ) = (N : ℝ) - 1 := by rw [hndef, Nat.cast_sub (by omega)]; simp
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hZpos := vandermondeLowerFactor_pos (r0 := r0) hl hm hr1κ
  have hsf : (0 : ℝ) < superfactorial n := by exact_mod_cast superfactorial_pos n
  set a : ℝ := (2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) with ha
  have ha0 : 0 < a := by rw [ha]; apply div_pos (by norm_num); nlinarith
  have hT0 : spacingThreshold m l κ r0 r1 = (superfactorial n : ℝ) ^ a *
      (vandermondeLowerFactor m l κ r0 r1) ^ a := by
    rw [spacingThreshold, mul_rpow hsf.le hZpos.le]
  have hsfa : (n : ℝ) ≤ exp 2 * (superfactorial n : ℝ) ^ a := by
    have h := le_exp_two_mul_superfactorial_rpow hn1
    have e : (2 : ℝ) / (n * (n + 1)) = a := by
      rw [ha, hnR]; congr 1; ring
    rwa [e] at h
  have hZa : exp Λ ≤ (vandermondeLowerFactor m l κ r0 r1) ^ a := by
    rw [rpow_def_of_pos hZpos]
    refine exp_le_exp.2 ?_
    have h1 : Λ ≤ a * ((N : ℝ) ^ 2 * Λ / 2) := by
      rw [ha]
      have hN1 : 0 < (N : ℝ) - 1 := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    calc Λ ≤ a * ((N : ℝ) ^ 2 * Λ / 2) := h1
      _ ≤ a * log (vandermondeLowerFactor m l κ r0 r1) := mul_le_mul_of_nonneg_left hZ ha0.le
      _ = log (vandermondeLowerFactor m l κ r0 r1) * a := mul_comm _ _
  have hexpΛ : exp Λ = 2 * exp 2 * L / ε := by
    rw [hΛ, exp_log (by positivity)]
  have hTpos : 0 < spacingThreshold m l κ r0 r1 := spacingThreshold_pos hl hm hr1κ
  have hkey : (n : ℝ) * exp Λ ≤ exp 2 * spacingThreshold m l κ r0 r1 := by
    rw [hT0]
    calc (n : ℝ) * exp Λ ≤ (exp 2 * (superfactorial n : ℝ) ^ a) *
        (vandermondeLowerFactor m l κ r0 r1) ^ a :=
          mul_le_mul hsfa hZa (exp_pos _).le (by positivity)
      _ = exp 2 * ((superfactorial n : ℝ) ^ a * (vandermondeLowerFactor m l κ r0 r1) ^ a) := by ring
  rw [hexpΛ] at hkey
  rw [← hnR, div_le_div_iff₀ hTpos (by positivity)]
  have he2 : 0 < exp (2 : ℝ) := exp_pos 2
  have : (n : ℝ) * (2 * exp 2 * L / ε) * ε = exp 2 * ((n : ℝ) * (2 * L)) := by
    field_simp
  nlinarith

/-- The number of integers `κ` with `J < κ < ⌈K⌉` is at most `K`. -/
theorem card_Ioo_ceil_le {J : ℕ} {K : ℝ} (hK : 0 ≤ K) : ((Ioo J ⌈K⌉₊).card : ℝ) ≤ K := by
  have h1 : (⌈K⌉₊ : ℝ) < K + 1 := Nat.ceil_lt_add_one hK
  rw [Nat.card_Ioo]
  rcases Nat.eq_zero_or_pos (⌈K⌉₊ - J - 1) with h0 | h0
  · rw [h0, Nat.cast_zero]; exact hK
  · have h2 : ⌈K⌉₊ - J - 1 + 1 ≤ ⌈K⌉₊ := by omega
    have h3 : ((⌈K⌉₊ - J - 1 : ℕ) : ℝ) + 1 ≤ ⌈K⌉₊ := by exact_mod_cast h2
    linarith

/-- The right side of Proposition 2.3:
`log C(m, l) - π(l) log m ≥ (1 - 1/K - 4/log l) l log m`. -/
theorem mass_rhs_ge {m l : ℕ} (hl2 : 2 ≤ l) (hlm : l < m) :
    (1 - 1 / logRatio m l - 4 / log l) * l * log m ≤
      log (m.choose l) - Nat.primeCounting l * log m := by
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  have hmR : (l : ℝ) < m := by exact_mod_cast hlm
  have hℓ : 0 < log (l : ℝ) := log_pos (by linarith)
  have hL : log (l : ℝ) < log m := log_lt_log (by linarith) hmR
  have hC := div_pow_le_choose (m := m) (l := l) (by omega) hlm.le
  have h1 : (l : ℝ) * (log m - log l) ≤ log (m.choose l) := by
    have := log_le_log (pow_pos (div_pos (by linarith) (by linarith)) _) hC
    rwa [log_pow, log_div (by linarith) (by linarith)] at this
  have h2 : (Nat.primeCounting l : ℝ) ≤ 4 * l / log l := by
    have := primeCounting_le_four_mul_div_log hlR
    rwa [Nat.floor_natCast] at this
  have h3 : (Nat.primeCounting l : ℝ) * log m ≤ 4 * l / log l * log m :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have hLm : log (m : ℝ) ≠ 0 := by linarith
  have e : (1 - 1 / logRatio m l - 4 / log l) * l * log m =
      (l : ℝ) * (log m - log l) - 4 * l / log l * log m := by
    unfold logRatio
    field_simp
  linarith

private theorem primePowerCountCutoff {m l N J κ : ℕ} {ε L ℓ K β Λ lam Y : ℝ}
    (hl2 : 2 ≤ l) (hlm : l < m) (hε0 : 0 < ε) (hL0 : 1 < L) (hL2 : 1 < log L)
    (hLdef : L = log (m : ℝ)) (hℓdef : ℓ = log (l : ℝ))
    (hK : 2 < K) (hNK : (N : ℝ) ≤ K) (hKL : L = K * ℓ)
    (hKleL : K ≤ L)
    (hβℓ : β * ℓ = log L) (hβ0 : 0 < β) (hΛdef : Λ = lambdaParam m ε)
    (hΛ0 : 0 < Λ) (hND : (N : ℝ) * (1 + (1 + 2 * β) * ℓ) ≤ L)
    (hYdef : Y = lam * l) (hY : (l : ℝ) ≤ Y) (hlogY : log Y = log lam + ℓ)
    (hloglamL : log lam ≤ log L) (hloglam : 0 ≤ log lam)
    (hJge : (K - N) + 2 + 2 * K * log (2 * K) / ℓ + √((2 * K ^ 2 * Λ + 4) / ℓ) ≤ J)
    (hlogK0 : 0 ≤ 2 * K * log (2 * K) / ℓ) (hJ2 : (2 : ℝ) ≤ J)
    (hJκ : J < κ) (hκK : (κ : ℝ) < K) :
    (powDvdBlockCount m l κ Y : ℝ) ≤ ε * Y / (2 * L) + K * (K + 2) * log L := by
  have hsq0 : 0 ≤ √((2 * K ^ 2 * Λ + 4) / ℓ) := sqrt_nonneg _
  have hYpos : 0 < Y := hY.trans_lt' (by exact_mod_cast (show 0 < l by omega))
  have hJκR : (J : ℝ) < κ := by exact_mod_cast hJκ
  set ξ : ℝ := κ - (K - N) with hξdef
  set r1 : ℕ := ⌊ξ / 2⌋₊ with hr1def
  have hξbig : 2 + 2 * K * log (2 * K) / ℓ + √((2 * K ^ 2 * Λ + 4) / ℓ) < ξ := by
    rw [hξdef]; linarith
  have hξ2 : 2 ≤ ξ := by linarith
  have hr1 : 1 ≤ r1 := Nat.le_floor (by norm_num; linarith)
  have hr1ξ : (r1 : ℝ) ≤ ξ / 2 := Nat.floor_le (by linarith)
  have hr1ξ' : ξ / 2 - 1 < r1 := by have := Nat.lt_floor_add_one (ξ / 2); linarith
  have hξN : ξ < N := by rw [hξdef]; linarith
  have h2r1 : 2 * r1 < N := by
    have : (2 * r1 : ℝ) < N := by linarith
    exact_mod_cast this
  set r0 : ℕ := N - r1 with hr0def
  have hr0 : 1 ≤ r0 := by omega
  have hr01 : r0 + r1 = N := by omega
  have hr1κ : r1 ≤ κ := by
    have : (r1 : ℝ) ≤ κ := by rw [hξdef] at hr1ξ; linarith
    exact_mod_cast this
  have hκ2 : 2 ≤ κ := by
    have : (2 : ℝ) < κ := by linarith
    exact_mod_cast this.le
  have hr0K : (r0 : ℝ) ≤ K := by
    have : (r0 : ℝ) ≤ N := by exact_mod_cast (show r0 ≤ N by omega)
    linarith
  have hm1 : 1 ≤ m := by omega
  have hlogZ :=
      log_vandermondeLowerFactor_ge (m := m) (l := l) (κ := κ) (r0 := r0) (r1 := r1) (K := K)
    (s := K - N) (ξ := ξ) (Λ := Λ) hl2 hm1 hr1κ hK
    (by simpa only [hLdef, hℓdef] using hKL)
    (by have : ((r0 : ℕ) : ℝ) + r1 = N := by exact_mod_cast hr01
        linarith) hξdef hr1ξ hr1ξ' hr0K hκK (by simpa only [hℓdef] using hξbig)
  have hNcast : ((r0 + r1 : ℕ) : ℝ) = N := by rw [hr01]
  have hZ : ((r0 + r1 : ℕ) : ℝ) ^ 2 * Λ / 2 ≤ log (vandermondeLowerFactor m l κ r0 r1) := by
    rw [hNcast]
    have : (N : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by linarith) hNK 2
    have : (N : ℝ) ^ 2 * Λ ≤ K ^ 2 * Λ := mul_le_mul_of_nonneg_right this hΛ0.le
    linarith
  have hsp := spacing_term_le (by omega) hm1 hr1κ (by omega) (zero_lt_one.trans hL0) hε0
    (by simpa only [hLdef, lambdaParam] using hΛdef) hΛ0.le hZ
  have hNV :=
      theoremA_nv_star (m := m) (l := l) (r0 := r0) (r1 := r1) (Y := Y) (β := β) hl2 hm1 hr0
    hr1 hY (by rw [← hℓdef, hlogY, add_mul, one_mul, hβℓ]; linarith) hβ0.le
    (by rw [hNcast, ← hℓdef, hβℓ]; exact log_le_log (by linarith) (hNK.trans hKleL))
    (by rw [hNcast, ← hℓdef, ← hLdef]; exact hND)
  have hcb := prime_power_count_bound hl2 hlm hY hκ2 hr0 hr1 hr1κ hNV
  rw [hNcast] at hcb hsp
  have hTpos : 0 < spacingThreshold m l κ r0 r1 := spacingThreshold_pos (by omega) hm1 hr1κ
  have hfirst : ((N : ℝ) - 1) * (Y - l) / spacingThreshold m l κ r0 r1 ≤ ε * Y / (2 * L) := by
    rw [mul_comm, mul_div_assoc]
    calc (Y - l) * (((N : ℝ) - 1) / spacingThreshold m l κ r0 r1) ≤ Y * (ε / (2 * L)) := by
          refine mul_le_mul (by linarith) hsp (div_nonneg (by linarith) hTpos.le) hYpos.le
      _ = ε * Y / (2 * L) := by ring
  have hYl : Y / l = lam := by
    rw [hYdef, mul_div_cancel_right₀ _ (by exact_mod_cast (show l ≠ 0 by omega))]
  have hsecond : (N : ℝ) * (1 + (κ + 1) * log (Y / l)) ≤ K * (K + 2) * log L := by
    rw [hYl]
    have h1 : (κ : ℝ) + 1 ≤ K + 1 := by linarith
    have h2 : ((κ : ℝ) + 1) * log lam ≤ (K + 1) * log L :=
      mul_le_mul h1 hloglamL hloglam (by linarith)
    have h3 : 1 + ((κ : ℝ) + 1) * log lam ≤ (K + 2) * log L := by
      have e : (K + 2) * log L = (K + 1) * log L + log L := by ring
      linarith
    calc (N : ℝ) * (1 + (κ + 1) * log lam) ≤ K * ((K + 2) * log L) :=
          mul_le_mul hNK h3 (by
            have : 0 ≤ ((κ : ℝ) + 1) * log lam := mul_nonneg (by positivity) hloglam
            linarith) (by linarith)
      _ = K * (K + 2) * log L := by ring
  linarith

/-- **Theorem A**: the bound for `J*` and the lower bound for `P(B)`. -/
theorem blockLargestPrime_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) {m l : ℕ}
    (hm : 16 ≤ m) (hl2 : 2 ≤ l) (hlm : l < m) (hl : 4 * log m ^ 2 * log (log m) / ε ≤ l)
    (hN : 2 ≤ nodeCount m l) :
    (exponentCutoff m l ε : ℝ) ≤
        6 + logRatio m l * (4 * logLogRatio m l + 1 / log l + √(2 * lambdaParam m ε / log l)) ∧
      (1 - 3 * ε - 1 / logRatio m l - 4 / log l) * l * log m / (exponentCutoff m l ε * log 4) <
          blockLargestPrime m l := by
  refine ⟨exponentCutoff_le hε0 hε hm hl2 hl hN, ?_⟩
  obtain ⟨hL2, hℓ40, hβ0, hβ, hℓ2, hLl, hK, hNK, h2K, hND, hεl⟩ :=
      theoremA_preliminary_bounds hε0 hε hm hl2 hl hN
  have hRHS := mass_rhs_ge hl2 hlm
  set L := log (m : ℝ) with hLdef
  set ℓ := log (l : ℝ) with hℓdef
  set K := logRatio m l with hKdef
  set β := logLogRatio m l with hβdef
  set N := nodeCount m l with hNdef
  set Λ := lambdaParam m ε with hΛdef
  set J := exponentCutoff m l ε with hJdef
  have hℓ0 : 0 < ℓ := by linarith
  have hL0 : 1 < L := by
    by_contra h
    have : log L ≤ 0 := log_nonpos (log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))
      (not_lt.1 h)
    linarith
  have hKL : L = K * ℓ := (div_mul_cancel₀ L hℓ0.ne').symm
  have hβℓ : β * ℓ = log L := div_mul_cancel₀ _ hℓ0.ne'
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : 0 ≤ K - N := by linarith
  have hlog2K : 0 ≤ log (2 * K) := log_nonneg (by linarith only [hK])
  have hJge : (K - N) + 2 + 2 * K * log (2 * K) / ℓ + √((2 * K ^ 2 * Λ + 4) / ℓ) ≤ J :=
    Nat.le_ceil _
  have hsq0 : 0 ≤ √((2 * K ^ 2 * Λ + 4) / ℓ) := sqrt_nonneg _
  have hlogK0 : 0 ≤ 2 * K * log (2 * K) / ℓ := by positivity
  have hJ2 : (2 : ℝ) ≤ J := by linarith
  have hΛ0 : 0 < Λ := by
    simp only [hΛdef, lambdaParam]
    refine log_pos ?_
    rw [lt_div_iff₀ hε0]
    have h1 : (1 : ℝ) < exp 2 := one_lt_exp_iff.2 (by norm_num)
    have h2 : 1 * 1 ≤ exp 2 * L := mul_le_mul h1.le hL0.le (by norm_num) (by positivity)
    linarith
  have hlog4 : 1 < log (4 : ℝ) := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have := exp_one_lt_d9
    linarith
  have hJ4 : 0 < (J : ℝ) * log 4 := by positivity
  set c := 1 - 3 * ε - 1 / K - 4 / ℓ with hcdef
  have hlpos : (0 : ℝ) < l := by linarith
  -- a prime factor of `C(m, l)`
  by_cases hc : c ≤ 0
  · have htarget : c * l * L / (J * log 4) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hlpos.le)
          (by linarith)) hJ4.le
    have hC1 : m.choose l ≠ 1 := by
      have h := div_pow_le_choose (m := m) (l := l) (by omega) hlm.le
      have h1 : (1 : ℝ) < ((m : ℝ) / l) ^ l := one_lt_pow₀ (by
        rw [lt_div_iff₀ hlpos, one_mul]; exact_mod_cast hlm) (by omega)
      intro h'
      rw [h'] at h
      push_cast at h
      linarith
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hC1
    exact lt_blockLargestPrime_of_dvd_choose hlm.le hp hpd
        (htarget.trans_lt (by exact_mod_cast hp.pos))
  rw [not_le] at hc
  set lam := c * L / (J * log 4) with hlamdef
  have htarget : c * l * L / (J * log 4) = lam * l := by rw [hlamdef]; ring
  rw [htarget]
  have hc1 : 0 < 1 - 1 / K - 4 / ℓ := by
    have : 0 < 3 * ε := by positivity
    linarith
  by_cases hlam : lam < 1
  · -- `λ < 1`: Proposition 2.3 with `Y = l` and an empty sum
    have hNk0 : ∀ κ : ℕ, (powDvdBlockCount m l κ (l : ℝ) : ℝ) = 0 := by
      intro κ
      simp only [powDvdBlockCount, Nat.floor_natCast, Nat.cast_eq_zero, card_eq_zero]
      ext p
      simp only [mem_filter, mem_Iic, notMem_empty, iff_false, not_and]
      intro hp hP
      exact absurd hP.2.1 (by omega)
    have hlt : (l : ℝ) < blockLargestPrime m l := by
      refine mass_inequality (J := 1) hl2 hlm le_rfl (fun _ => 0) (fun κ _ _ => by rw [hNk0]) ?_
      simp only [sum_const_zero, mul_zero, add_zero, sub_self]
      have : 0 < (1 - 1 / K - 4 / ℓ) * l * L := mul_pos (mul_pos hc1 hlpos) (by linarith)
      linarith
    calc lam * l < 1 * l := mul_lt_mul_of_pos_right hlam hlpos
      _ = l := one_mul _
      _ < blockLargestPrime m l := hlt
  -- `λ ≥ 1`: the main case
  rw [not_lt] at hlam
  set Y := lam * l with hYdef
  have hc1' : c ≤ 1 := by
    have : 0 < 1 / K := by positivity
    have : 0 < 4 / ℓ := by positivity
    linarith
  have hJ41 : (1 : ℝ) ≤ J * log 4 := by
    have := mul_le_mul hJ2 hlog4.le (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hlamL : lam ≤ L := by
    rw [hlamdef, div_le_iff₀ hJ4]
    calc c * L ≤ 1 * L := mul_le_mul_of_nonneg_right hc1' (by linarith)
      _ ≤ (J * log 4) * L := mul_le_mul_of_nonneg_right hJ41 (by linarith)
      _ = L * (J * log 4) := by ring
  have hY : (l : ℝ) ≤ Y := le_mul_of_one_le_left hlpos.le hlam
  have hYpos : 0 < Y := by linarith
  have hloglam : 0 ≤ log lam := log_nonneg hlam
  have hloglamL : log lam ≤ log L := log_le_log (by linarith) hlamL
  have hlogY : log Y = log lam + ℓ := by
    rw [hYdef, log_mul (by linarith) (by linarith)]
  have hlogLℓ : log L ≤ ℓ / 2 := by
    rw [← hβℓ]
    have := mul_le_mul_of_nonneg_right hβ hℓ0.le
    linarith
  have hlogY2 : log Y ≤ 2 * ℓ := by rw [hlogY]; linarith
  have hlogY0 : 0 ≤ log Y := by rw [hlogY]; linarith
  set Nbar : ℝ := ε * Y / (2 * L) + K * (K + 2) * log L with hNbar
  have hcount : ∀ κ : ℕ, J < κ → (κ : ℝ) < K → (powDvdBlockCount m l κ Y : ℝ) ≤ Nbar := by
    intro κ hJκ hκK
    have hKleL : K ≤ L := by linarith only [h2K, hK]
    exact primePowerCountCutoff hl2 hlm hε0 hL0 hL2 hLdef hℓdef hK hNK hKL hKleL hβℓ hβ0 hΛdef
      hΛ0 hND hYdef hY hlogY hloglamL hloglam hJge hlogK0 hJ2 hJκ hκK
  -- Proposition 2.3 with `J = J*`
  refine mass_inequality (J := J) hl2 hlm hY (fun _ => Nbar) hcount ?_
  have hcard : ((Ioo J ⌈K⌉₊).card : ℝ) ≤ K := card_Ioo_ceil_le (by linarith)
  have hNbar0 : 0 ≤ Nbar :=
    add_nonneg (div_nonneg (mul_nonneg hε0.le hYpos.le) (by linarith))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have hsum : log Y * ∑ _κ ∈ Ioo J ⌈K⌉₊, Nbar ≤ 2 * ε * l * L := by
    rw [sum_const, nsmul_eq_mul]
    have hlogL0 : 0 ≤ log L := by linarith
    calc log Y * (((Ioo J ⌈K⌉₊).card : ℝ) * Nbar) ≤ (2 * ℓ) * (K * Nbar) :=
          mul_le_mul hlogY2 (mul_le_mul_of_nonneg_right hcard hNbar0)
            (mul_nonneg (Nat.cast_nonneg _) hNbar0) (by linarith)
      _ = ε * Y * (K * ℓ / L) + 2 * K ^ 2 * (K + 2) * ℓ * log L := by
          rw [hNbar]; field_simp
      _ = ε * Y + 2 * K ^ 2 * (K + 2) * ℓ * log L := by
          rw [← hKL, div_self (by linarith), mul_one]
      _ ≤ ε * l * L + ε * l * L := by
          have h1 : ε * Y ≤ ε * l * L := by
            have := mul_le_mul_of_nonneg_left hlamL (show 0 ≤ ε * l by positivity)
            calc ε * Y = ε * l * lam := by rw [hYdef]; ring
              _ ≤ ε * l * L := this
          have h2 : 2 * K ^ 2 * (K + 2) * ℓ * log L ≤ ε * l * L := by
            have hK2ℓ : (K + 2) * ℓ ≤ 2 * L := by
              rw [hKL]
              have := mul_le_mul_of_nonneg_right (show K + 2 ≤ 2 * K by linarith) hℓ0.le
              linarith
            have hKL' : K ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
            have h4 : 4 * K ^ 2 * log L ≤ ε * l := by
              have := mul_le_mul_of_nonneg_right hKL' hlogL0
              linarith
            have e : 2 * K ^ 2 * (K + 2) * ℓ * log L = K ^ 2 * log L * ((K + 2) * ℓ) * 2 := by
              ring
            rw [e]
            have hK2L : 0 ≤ K ^ 2 * log L := mul_nonneg (sq_nonneg _) hlogL0
            have h5 := mul_le_mul_of_nonneg_left hK2ℓ hK2L
            have h6 : 4 * K ^ 2 * log L * L ≤ ε * l * L :=
              mul_le_mul_of_nonneg_right h4 (by linarith)
            linarith
          linarith
      _ = 2 * ε * l * L := by ring
  have htheta : (J : ℝ) * (θ Y - θ l) ≤ c * l * L := by
    have h1 : θ Y - θ l ≤ log 4 * Y := by
      have := theta_le_log4_mul_x hYpos.le
      have := theta_nonneg (l : ℝ)
      linarith
    calc (J : ℝ) * (θ Y - θ l) ≤ J * (log 4 * Y) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = c * l * L := by rw [hYdef, hlamdef]; field_simp
  have : 0 < ε * l * L := mul_pos (mul_pos hε0 hlpos) (by linarith)
  change (J : ℝ) * (θ Y - θ l) + log Y * ∑ _κ ∈ Ioo J ⌈K⌉₊, Nbar <
    log (m.choose l) - Nat.primeCounting l * L
  linarith

end LargePrimeGaps
