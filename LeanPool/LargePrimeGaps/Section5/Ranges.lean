/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Inputs
public import LeanPool.LargePrimeGaps.Section4.TheoremA

/-!
# §5.2: the four ranges of the proof of Theorem 1.1

Throughout `ℓ = log h = t ^ 3` and `log ℓ = s ^ 3`, so that `g = h ℓ^{4/3} / (log ℓ)^{1/3}`
equals `h t⁴ / s` and the switch point is `L₂* = ℓ^{1/3} (log ℓ)^{2/3} = t s²`. Each lemma takes
the numerical conditions "for large `h`" as explicit hypotheses on `t` and `s`;
`Section5/Theorem11.lean` shows that they hold eventually.

* `range1` (range I, `x² ≤ 4h³`, from `BHP`): `P(x, h) ≥ x`.
* `range2` (range II, `x² > 4h³`, `log x ≤ ℓ^{4/3} + 1`, from `Sander` with `j = 1`, `ν = 1/2`):
  `P(x, h) ≥ h t⁴`.
* `range3` (range III, `log (x-1) > ℓ^{4/3}`, `log₂ (x-1) ≤ t s²`, from Theorem A with
  `ε = 1/10`, `l = h`, `m = x + h - 1`): `P(x, h) ≥ h t⁴ / (88 s)`; `range3_sharp` gives the
  constant `(0.7 - δ)/((√2 + 4δ) log 4)`.
* `range4` (range IV, `log₂ (x-1) > t s²`, from `ST76` with `A = 3`, `n = x - 1`):
  `P(x, h) ≥ c_ST h t⁴ / (3 s)`; `range4_sharp` gives `c_ST (3 - 3ε)`.

The seams between the notations of the sources are `runLargestPrimeWithPower_le_runLargestPrime`
(Sander's block `u, …, u + k` with `k = h - 1`), `blockLargestPrime_eq_runLargestPrime` (Theorem A's
block with `m = x + h - 1`) and `prod_Icc_sub_one_add_eq` (the block `∏_{i=1}^h (n + i)` of `ST76`
with `n = x - 1`), all in `Defs.lean`.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real

/-- `log 2 ≤ 1`. -/
theorem log_two_le_one : log (2 : ℝ) ≤ 1 := by
  have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- **Range I**. -/
theorem range1 {y₀ h x : ℕ}
    (hy : ∀ y : ℕ, y₀ ≤ y → ∃ p : ℕ, p.Prime ∧ (y : ℝ) - (y : ℝ) ^ (0.525 : ℝ) ≤ p ∧ p ≤ y)
    (hy₀ : y₀ ≤ h) (h2048 : 2048 ≤ h) (hx : h < x) (hx2 : x ^ 2 ≤ 4 * h ^ 3) :
    (x : ℝ) ≤ runLargestPrime x h := by
  obtain ⟨p, hp, hlo, hhi⟩ := hy (x + h - 1) (by omega)
  have hYR : ((x + h - 1 : ℕ) : ℝ) = x + h - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hYR] at hlo
  set Y : ℝ := x + h - 1 with hY
  have hH : (2048 : ℝ) ≤ h := by exact_mod_cast h2048
  have hxH : (h : ℝ) < x := by exact_mod_cast hx
  have hx2R : (x : ℝ) ^ 2 ≤ 4 * (h : ℝ) ^ 3 := by exact_mod_cast hx2
  have hY0 : 0 ≤ Y := by rw [hY]; linarith
  -- `Y² ≤ 9 h³`
  have hY2 : Y ^ 2 ≤ 9 * (h : ℝ) ^ 3 := by
    have h1 : Y ^ 2 ≤ ((x : ℝ) + h) ^ 2 := pow_le_pow_left₀ hY0 (by rw [hY]; linarith) 2
    have h2 : 2 * (h : ℝ) ^ 2 ≤ (h : ℝ) ^ 3 := by nlinarith
    nlinarith [sq_nonneg ((x : ℝ) - h)]
  -- `Y ^ 42 ≤ (h - 1) ^ 80`
  have hY42 : Y ^ 42 ≤ ((h : ℝ) - 1) ^ 80 := by
    calc Y ^ 42 = (Y ^ 2) ^ 21 := by rw [← pow_mul]
      _ ≤ (9 * (h : ℝ) ^ 3) ^ 21 := pow_le_pow_left₀ (by positivity) hY2 21
      _ = 9 ^ 21 * (h : ℝ) ^ 63 := by rw [mul_pow, ← pow_mul]
      _ ≤ (2048 ^ 17 / 2 ^ 80) * (h : ℝ) ^ 63 := by gcongr; norm_num
      _ ≤ ((h : ℝ) ^ 17 / 2 ^ 80) * (h : ℝ) ^ 63 := by gcongr
      _ = ((h : ℝ) / 2) ^ 80 := by rw [div_pow, div_mul_eq_mul_div, ← pow_add]
      _ ≤ ((h : ℝ) - 1) ^ 80 := pow_le_pow_left₀ (by positivity) (by linarith) 80
  have hpow : Y ^ (0.525 : ℝ) ≤ (h : ℝ) - 1 := by
    have e : (Y ^ (0.525 : ℝ)) ^ 80 = Y ^ 42 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0]; norm_num
    rw [← pow_le_pow_iff_left₀ (by positivity) (by linarith) (by norm_num : (80 : ℕ) ≠ 0), e]
    exact hY42
  have hxp : x ≤ p := by
    have : (x : ℝ) ≤ p := by rw [hY] at hpow; linarith
    exact_mod_cast this
  have hpx : x + (p - x) = p := by omega
  have := le_runLargestPrime (x := x) (h := h) (by omega) hp (show p - x < h by omega) (by rw [hpx])
  exact_mod_cast hxp.trans this

/-- **Range II**, with Sander's constants `δ, k_S, c₇, C` for `j = 1`,
`ν = 1/2`. -/
theorem range2 {δ c₇ C : ℝ} {kS : ℕ} (hδ : 0 < δ) (hc₇ : 0 < c₇) (hC : 0 < C)
    (hSan : ∀ k u : ℕ, kS < k → (k : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤ u →
      (u : ℝ) ≤ (k : ℝ) ^ (δ * √(log k / log (log k))) →
      C * (k : ℝ) ^ (1 / ((1 : ℕ) : ℝ) + c₇ * (log k / log u) ^ 2) ≤ runLargestPrimeWithPower 1 u k)
    {h x : ℕ} {t : ℝ} (hk : kS + 1 < h) (hx : h < x) (hx2 : 4 * h ^ 3 < x ^ 2)
    (hℓ : log h = t ^ 3) (ht : 2 ≤ t) (hlogt : 96 * log t ≤ δ ^ 2 * t)
    (hexp : t ^ 4 ≤ C / 2 * exp (c₇ * t / 32)) (hlx : log x ≤ t ^ 4 + 1) :
    h * t ^ 4 ≤ runLargestPrime x h := by
  have hkS : kS < h - 1 := by omega
  have hH : (2 : ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by omega)
  have hkR : ((h - 1 : ℕ) : ℝ) = h - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hk1 : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by rw [hkR]; linarith
  have hk0 : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by linarith
  have hxR : (h : ℝ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have ht3 : (8 : ℝ) ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  set κ := log ((h - 1 : ℕ) : ℝ) with hκ
  have hκlo : t ^ 3 / 2 ≤ κ := by
    have h1 : log ((h : ℝ) / 2) ≤ κ := log_le_log (by positivity) (by rw [hkR]; linarith)
    rw [log_div (by positivity) (by norm_num), hℓ] at h1
    linarith [log_two_le_one]
  have hκhi : κ ≤ t ^ 3 := by rw [← hℓ]; exact log_le_log hk0 (by rw [hkR]; linarith)
  have hκ1 : 1 < κ := by linarith
  have hlogκ0 : 0 < log κ := log_pos hκ1
  have hlogt0 : 0 < log t := log_pos (by linarith)
  have hlogκ : log κ ≤ 3 * log t := by
    have := log_le_log (by linarith) hκhi
    rwa [log_pow, Nat.cast_ofNat] at this
  -- Sander's lower condition `k ^ (3/2) ≤ u`
  have hc1 : ((h - 1 : ℕ) : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤ x := by
    have e : (((h - 1 : ℕ) : ℝ) ^ (1 + (1 / 2 : ℝ))) ^ 2 = ((h - 1 : ℕ) : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
    rw [← pow_le_pow_iff_left₀ (by positivity) hx0.le two_ne_zero, e]
    have h1 : ((h - 1 : ℕ) : ℝ) ^ 3 ≤ (h : ℝ) ^ 3 :=
      pow_le_pow_left₀ hk0.le (by rw [hkR]; linarith) 3
    have hx2R : 4 * (h : ℝ) ^ 3 < (x : ℝ) ^ 2 := by exact_mod_cast hx2
    nlinarith [pow_pos (by linarith : (0 : ℝ) < h) 3]
  -- Sander's upper condition `u ≤ k ^ (δ (log k / log log k) ^ (1/2))`
  have hc2 : (x : ℝ) ≤ ((h - 1 : ℕ) : ℝ) ^ (δ * √(κ / log κ)) := by
    rw [Real.rpow_def_of_pos hk0, ← hκ]
    have hr : t ^ 3 / 2 / (3 * log t) ≤ κ / log κ :=
      div_le_div₀ (by linarith) hκlo (by positivity) hlogκ
    have hw : 4 * t ≤ δ * √(κ / log κ) := by
      have hr0 : 0 ≤ κ / log κ := by positivity
      have hsq : (δ * √(κ / log κ)) ^ 2 = δ ^ 2 * (κ / log κ) := by
        rw [mul_pow, Real.sq_sqrt hr0]
      rw [← pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero, hsq]
      have h1 : 16 * t ^ 2 ≤ δ ^ 2 * (t ^ 3 / 2 / (3 * log t)) := by
        rw [show δ ^ 2 * (t ^ 3 / 2 / (3 * log t)) = δ ^ 2 * t ^ 3 / (6 * log t) by ring,
          le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hlogt (sq_nonneg t)]
      nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg δ)]
    have : log x ≤ κ * (δ * √(κ / log κ)) := by
      have h1 : (t ^ 3 / 2) * (4 * t) ≤ κ * (δ * √(κ / log κ)) :=
        mul_le_mul hκlo hw (by linarith) (by linarith)
      nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
    calc (x : ℝ) = exp (log x) := (exp_log hx0).symm
      _ ≤ _ := exp_le_exp.2 this
  have hlx0 : 0 < log (x : ℝ) := log_pos (by linarith)
  have hexpo : 1 + c₇ * (κ / (t ^ 4 + 1)) ^ 2 ≤ 1 / ((1 : ℕ) : ℝ) + c₇ * (κ / log x) ^ 2 := by
    have h1 : κ / (t ^ 4 + 1) ≤ κ / log x := div_le_div_of_nonneg_left (by linarith) hlx0 hlx
    have h0 : 0 ≤ κ / (t ^ 4 + 1) := by positivity
    have h2 : (κ / (t ^ 4 + 1)) ^ 2 ≤ (κ / log x) ^ 2 := pow_le_pow_left₀ h0 h1 2
    simp only [Nat.cast_one, div_one]
    nlinarith
  have hval : ((h - 1 : ℕ) : ℝ) ^ (1 + c₇ * (κ / (t ^ 4 + 1)) ^ 2) =
      ((h - 1 : ℕ) : ℝ) * exp (c₇ * κ ^ 3 / (t ^ 4 + 1) ^ 2) := by
    rw [Real.rpow_add hk0, Real.rpow_one, Real.rpow_def_of_pos hk0, ← hκ]
    congr 2
    field_simp
  have hcube : t / 32 ≤ κ ^ 3 / (t ^ 4 + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (t ^ 3 / 2) ^ 3 ≤ κ ^ 3 := pow_le_pow_left₀ (by positivity) hκlo 3
    have h4 : 1 ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
    have h2 : (t ^ 4 + 1) ^ 2 ≤ (2 * t ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc t / 32 * (t ^ 4 + 1) ^ 2 ≤ t / 32 * (2 * t ^ 4) ^ 2 := by gcongr
      _ = (t ^ 3 / 2) ^ 3 := by ring
      _ ≤ κ ^ 3 := h1
  have hE : exp (c₇ * t / 32) ≤ exp (c₇ * κ ^ 3 / (t ^ 4 + 1) ^ 2) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hcube hc₇.le)
  calc (h : ℝ) * t ^ 4 ≤ h * (C / 2 * exp (c₇ * t / 32)) := by gcongr
    _ = C * ((h : ℝ) / 2) * exp (c₇ * t / 32) := by ring
    _ ≤ C * ((h - 1 : ℕ) : ℝ) * exp (c₇ * κ ^ 3 / (t ^ 4 + 1) ^ 2) := by
        gcongr
        rw [hkR]; linarith
    _ = C * ((h - 1 : ℕ) : ℝ) ^ (1 + c₇ * (κ / (t ^ 4 + 1)) ^ 2) := by rw [hval]; ring
    _ ≤ C * ((h - 1 : ℕ) : ℝ) ^ (1 / ((1 : ℕ) : ℝ) + c₇ * (κ / log x) ^ 2) := by gcongr
    _ ≤ runLargestPrimeWithPower 1 x (h - 1) := hSan (h - 1) x hkS hc1 hc2
    _ ≤ runLargestPrime x h :=
        by exact_mod_cast runLargestPrimeWithPower_le_runLargestPrime (x := x) (h := h)
            (by omega) (by omega)

/-- Range III: the hypotheses `l ≥ 4 (log m)² log₂ m / ε` and `N ≥ 2` of Theorem A for
`ε = 1/10`, `l = h`, `m = x + h - 1`. -/
theorem range3_theoremA_hyps {h x : ℕ} {t s : ℝ} (h16 : 16 ≤ h) (hx : h < x) (hℓ : log h = t ^ 3)
    (ht : 10 ≤ t) (hs : 1 ≤ s) (hst : s ^ 3 ≤ t)
    (hlo : t ^ 4 ≤ log ((x - 1 : ℕ) : ℝ)) (hhi : log (log ((x - 1 : ℕ) : ℝ)) ≤ t * s ^ 2) :
    t ^ 4 ≤ log ((x + h - 1 : ℕ) : ℝ) ∧ log (log ((x + h - 1 : ℕ) : ℝ)) ≤ t * s ^ 2 + 1 ∧
      4 * log ((x + h - 1 : ℕ) : ℝ) ^ 2 * log (log ((x + h - 1 : ℕ) : ℝ)) / (1 / 10) ≤
        (h : ℝ) ∧ 2 ≤ nodeCount (x + h - 1) h := by
  have hHR : (16 : ℝ) ≤ h := by exact_mod_cast h16
  have hXh : (h : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : h ≤ x - 1)
  have hmX : ((x - 1 : ℕ) : ℝ) ≤ ((x + h - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : x - 1 ≤ x + h - 1)
  have hm2X : ((x + h - 1 : ℕ) : ℝ) ≤ 2 * ((x - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : x + h - 1 ≤ 2 * (x - 1))
  have hX0 : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by linarith
  have ht4 : (10000 : ℝ) ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
  have ht3 : (1000 : ℝ) ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  set M := log ((x + h - 1 : ℕ) : ℝ) with hM
  have hMlo : t ^ 4 ≤ M := hlo.trans (log_le_log hX0 hmX)
  have hM0 : 0 < M := by linarith
  have hlogM : log M ≤ t * s ^ 2 + 1 := by
    have h1 : M ≤ 2 * log ((x - 1 : ℕ) : ℝ) := by
      have := log_le_log (by linarith) hm2X
      rw [log_mul (by norm_num) hX0.ne'] at this
      linarith [log_two_le_one]
    have h2 : log M ≤ log (2 * log ((x - 1 : ℕ) : ℝ)) := log_le_log hM0 h1
    rw [log_mul (by norm_num) (by linarith)] at h2
    linarith [log_two_le_one]
  have hlogM0 : 0 < log M := log_pos (by linarith)
  have hs2 : s ^ 2 ≤ t := by nlinarith
  have hH : (h : ℝ) = exp (t ^ 3) := by rw [← hℓ, exp_log (by linarith)]
  refine ⟨hMlo, hlogM, ?_, ?_⟩
  · obtain ⟨L, hLdef⟩ : ∃ L, L = t * s ^ 2 + 1 := ⟨_, rfl⟩
    have hML : M ≤ exp L := by
      rw [← exp_log hM0]; exact exp_le_exp.2 (hLdef ▸ hlogM)
    have hLexp : log M ≤ exp L := by
      linarith [add_one_le_exp L]
    have h40 : (40 : ℝ) ≤ exp 6 := by
      have e6 : exp 6 = exp 1 ^ 6 := by rw [← exp_natCast_mul]; norm_num
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      rw [e6]; nlinarith [pow_le_pow_left₀ (by norm_num) h2 6]
    have hL : 6 + L + L + L ≤ t ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hs2 (by linarith : (0 : ℝ) ≤ t)
      have h2 := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
      rw [hLdef]; nlinarith
    calc 4 * M ^ 2 * log M / (1 / 10) = 40 * (M ^ 2 * log M) := by ring
      _ ≤ 40 * (exp L ^ 2 * exp L) := by gcongr
      _ ≤ exp 6 * (exp L ^ 2 * exp L) := by gcongr
      _ = exp (6 + L + L + L) := by rw [exp_add, exp_add, exp_add]; ring
      _ ≤ exp (t ^ 3) := exp_le_exp.2 hL
      _ = h := hH.symm
  · unfold nodeCount logLogRatio
    apply Nat.le_floor
    have hℓ0 : 0 < log (h : ℝ) := by rw [hℓ]; positivity
    rw [← hM, show 1 + (1 + 2 * (log M / log (h : ℝ))) * log (h : ℝ) =
      1 + log (h : ℝ) + 2 * log M by field_simp; ring, le_div_iff₀ (by positivity), hℓ]
    have hsq : log M ≤ 2 * √M := by
      have := log_le_sub_one_of_pos (sqrt_pos.2 hM0)
      rw [log_sqrt hM0.le] at this; linarith
    have h16' : 16 ≤ √M := by rw [Real.le_sqrt (by norm_num) hM0.le]; linarith
    have hMs : √M * √M = M := mul_self_sqrt hM0.le
    have h8 : 8 * √M ≤ M / 2 := by nlinarith
    have ht43 : 10 * t ^ 3 ≤ t ^ 4 := by
      have := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ t ^ 3)
      linarith [show t * t ^ 3 = t ^ 4 by ring]
    push_cast
    linarith

/-- Range III: the factor `6/K + Ξ`, with `ℓ = t³`. -/
theorem rangeIII_xi_le {t s β Λ : ℝ} (ht : 10 ≤ t) (hs : 1 ≤ s) (hst : s ^ 3 ≤ t)
    (hβ : β ≤ (t * s ^ 2 + 1) / t ^ 3) (hΛ : Λ ≤ 22 + t * s ^ 2) :
    4 * β + 1 / t ^ 3 + √(2 * Λ / t ^ 3) ≤ 16 * s / t := by
  have hs2 : s ^ 2 ≤ t := by nlinarith
  have hst' : s ≤ t := by nlinarith
  have hts2 : t ≤ t * s ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hs)
  have ht3 : t ≤ t ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a1 : t ^ 2 * s ^ 2 ≤ s * t ^ 3 := by
    have := mul_le_mul_of_nonneg_left hst' (by positivity : (0 : ℝ) ≤ s * t ^ 2)
    calc t ^ 2 * s ^ 2 = s * t ^ 2 * s := by ring
      _ ≤ s * t ^ 2 * t := this
      _ = s * t ^ 3 := by ring
  have a2 : t ≤ s * t ^ 3 := ht3.trans (le_mul_of_one_le_left (by positivity) hs)
  have h1 : 4 * ((t * s ^ 2 + 1) / t ^ 3) ≤ 8 * s / t := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have e : 4 * (t * s ^ 2 + 1) * t = 4 * (t ^ 2 * s ^ 2) + 4 * t := by ring
    have e' : 8 * s * t ^ 3 = 8 * (s * t ^ 3) := by ring
    rw [e, e']
    linarith
  have h2 : 1 / t ^ 3 ≤ s / t := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h3 : √(2 * Λ / t ^ 3) ≤ 7 * s / t := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity),
      show (7 * s / t) ^ 2 * t ^ 3 = 49 * (t * s ^ 2) by field_simp; ring]
    linarith
  have h4 : 16 * s / t = 8 * s / t + s / t + 7 * s / t := by ring
  linarith

/-- Range III: from the conclusion of Theorem A to `h t⁴ / (88 s)`. -/
theorem range3_of_theoremA_bound {t s K M J Ξ H : ℝ} (ht : 10 ≤ t) (hs : 1 ≤ s) (hH : 0 < H)
    (hKt : t ≤ K) (hMK : M = K * t ^ 3) (hJ0 : 0 < J) (hJ : J ≤ 6 + K * Ξ)
    (hΞ : Ξ ≤ 16 * s / t) :
    H * t ^ 4 / (88 * s) ≤ (1 - 3 * (1 / 10) - 1 / K - 4 / t ^ 3) * H * M / (J * log 4) := by
  have ht3 : (1000 : ℝ) ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have hF : 1 / 2 ≤ 1 - 3 * (1 / 10 : ℝ) - 1 / K - 4 / t ^ 3 := by
    have h1 : 1 / K ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 4 / t ^ 3 ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hlog4 : log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith [log_two_le_one]
  have hlog40 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hK0 : 0 < K := by linarith
  have hQ1 : J ≤ 22 * K * s / t := by
    refine hJ.trans ?_
    have h6 : 6 ≤ 6 * K * s / t := by
      rw [le_div_iff₀ (by positivity)]
      have : t ≤ K * s := hKt.trans (le_mul_of_one_le_right hK0.le hs)
      linarith
    have h7 := mul_le_mul_of_nonneg_left hΞ hK0.le
    have h8 : K * (16 * s / t) = 16 * K * s / t := by ring
    have h9 : 22 * K * s / t = 6 * K * s / t + 16 * K * s / t := by ring
    linarith
  have hQ : J * log 4 ≤ 44 * K * s / t := by
    calc J * log 4 ≤ 22 * K * s / t * 2 := by gcongr
      _ = 44 * K * s / t := by ring
  have hM0 : 0 ≤ M := by rw [hMK]; positivity
  calc H * t ^ 4 / (88 * s) = 1 / 2 * H * M / (44 * K * s / t) := by
        rw [hMK]; field_simp; ring
    _ ≤ _ := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hH.le) hM0)
        (mul_pos hJ0 hlog40) hQ

/-- Range III: the conclusion of Theorem A (`blockLargestPrime_lower_bound`, `ε = 1/10`, `l = h`,
`m = x + h - 1`) with the quantities `K, J*, β, Λ, log m` bounded in terms of `t, s`
(§5.2, range III). -/
theorem range3_theoremA_bound_ts {h x : ℕ} {t s : ℝ} (h16 : 16 ≤ h) (hx : h < x)
    (hℓ : log h = t ^ 3)
    (ht : 10 ≤ t) (hs : 1 ≤ s) (hst : s ^ 3 ≤ t)
    (hlo : t ^ 4 ≤ log ((x - 1 : ℕ) : ℝ)) (hhi : log (log ((x - 1 : ℕ) : ℝ)) ≤ t * s ^ 2) :
    ∃ K J β Λ M : ℝ, t ≤ K ∧ M = K * t ^ 3 ∧ 0 < J ∧
      J ≤ 6 + K * (4 * β + 1 / t ^ 3 + √(2 * Λ / t ^ 3)) ∧
      β ≤ (t * s ^ 2 + 1) / t ^ 3 ∧ Λ ≤ 22 + t * s ^ 2 ∧
      (1 - 3 * (1 / 10) - 1 / K - 4 / t ^ 3) * h * M / (J * log 4) < runLargestPrime x h := by
  obtain ⟨hMlo, hlogM, hl, hN⟩ := range3_theoremA_hyps h16 hx hℓ ht hs hst hlo hhi
  have hm16 : 16 ≤ x + h - 1 := by omega
  have hlm : h < x + h - 1 := by omega
  obtain ⟨hJ, hP⟩ :=
    blockLargestPrime_lower_bound (ε := 1 / 10) (by norm_num) (by norm_num) hm16
        (by omega) hlm hl hN
  obtain ⟨-, -, -, -, -, -, hK2, hNK, -, -, -⟩ :=
    theoremA_preliminary_bounds (ε := 1 / 10) (by norm_num) (by norm_num) hm16 (by omega) hl hN
  rw [blockLargestPrime_eq_runLargestPrime (by omega)] at hP
  have ht3 : (0 : ℝ) < t ^ 3 := by positivity
  have hM0 : 0 < log ((x + h - 1 : ℕ) : ℝ) := by
    linarith [show (0 : ℝ) < t ^ 4 by positivity]
  have hJ0 : (0 : ℝ) < exponentCutoff (x + h - 1) h (1 / 10) := by
    have : 0 < exponentCutoff (x + h - 1) h (1 / 10) := by
      unfold exponentCutoff
      rw [Nat.ceil_pos]
      have : 0 ≤ log (2 * logRatio (x + h - 1) h) := log_nonneg (by linarith)
      have : 0 ≤ 2 * logRatio (x + h - 1) h * log (2 * logRatio (x + h - 1) h) /
        log (h : ℝ) := by rw [hℓ]; positivity
      have := sqrt_nonneg ((2 * logRatio (x + h - 1) h ^ 2 *
        lambdaParam (x + h - 1) (1 / 10) + 4) / log (h : ℝ))
      linarith
    exact_mod_cast this
  have hKdef : logRatio (x + h - 1) h = log ((x + h - 1 : ℕ) : ℝ) / t ^ 3 := by
    rw [logRatio, hℓ]
  have hKt : t ≤ logRatio (x + h - 1) h := by
    rw [hKdef, le_div_iff₀ ht3]; nlinarith
  have hMK : log ((x + h - 1 : ℕ) : ℝ) = logRatio (x + h - 1) h * t ^ 3 := by
    rw [hKdef]; field_simp
  have hβ : logLogRatio (x + h - 1) h ≤ (t * s ^ 2 + 1) / t ^ 3 := by
    unfold logLogRatio; rw [hℓ]; exact div_le_div_of_nonneg_right hlogM ht3.le
  have hΛ : lambdaParam (x + h - 1) (1 / 10) ≤ 22 + t * s ^ 2 := by
    unfold lambdaParam
    rw [show 2 * exp 2 * log ((x + h - 1 : ℕ) : ℝ) / (1 / 10) =
        20 * exp 2 * log ((x + h - 1 : ℕ) : ℝ) by ring,
      log_mul (by positivity) hM0.ne', log_mul (by norm_num) (exp_pos 2).ne', log_exp]
    have : log (20 : ℝ) ≤ 19 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20); linarith
    linarith
  rw [hℓ] at hJ hP
  exact ⟨_, _, _, _, _, hKt, hMK, hJ0, hJ, hβ, hΛ, hP⟩

/-- **Range III**: Theorem A (`blockLargestPrime_lower_bound`) with `ε = 1/10`,
`l = h`, `m = x + h - 1`. -/
theorem range3 {h x : ℕ} {t s : ℝ} (h16 : 16 ≤ h) (hx : h < x) (hℓ : log h = t ^ 3)
    (ht : 10 ≤ t) (hs : 1 ≤ s) (hst : s ^ 3 ≤ t)
    (hlo : t ^ 4 < log ((x - 1 : ℕ) : ℝ)) (hhi : log (log ((x - 1 : ℕ) : ℝ)) ≤ t * s ^ 2) :
    h * t ^ 4 / (88 * s) ≤ runLargestPrime x h := by
  obtain ⟨K, J, β, Λ, M, hKt, hMK, hJ0, hJ, hβ, hΛ, hP⟩ :=
    range3_theoremA_bound_ts h16 hx hℓ ht hs hst hlo.le hhi
  exact (range3_of_theoremA_bound ht hs (by positivity) hKt hMK hJ0 hJ
      (rangeIII_xi_le ht hs hst hβ hΛ)).trans
    hP.le

/-- Range III with the paper's constant: the factor `6/K + Ξ` is at most
`(s/t)(√2 + 4δ)` and `1 - 3ε - 1/K - 4/ℓ ≥ 0.7 - δ` once `t` is large in terms of `δ`. -/
theorem range3_sharp_of_theoremA_bound {t s K M J β Λ H δ : ℝ} (hs : 1 ≤ s) (hH : 0 < H)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (htδ : 100 ≤ δ * t) (hsδ : 6 ≤ δ * s)
    (hsδ' : 8 * s ≤ δ * t) (hKt : t ≤ K) (hMK : M = K * t ^ 3) (hJ0 : 0 < J)
    (hJ : J ≤ 6 + K * (4 * β + 1 / t ^ 3 + √(2 * Λ / t ^ 3)))
    (hβ : β ≤ (t * s ^ 2 + 1) / t ^ 3) (hΛ : Λ ≤ 22 + t * s ^ 2) :
    (7 / 10 - δ) / ((√2 + 4 * δ) * log 4) * (H * t ^ 4 / s) ≤
      (1 - 3 * (1 / 10) - 1 / K - 4 / t ^ 3) * H * M / (J * log 4) := by
  have ht0 : 0 < t := by
    by_contra hc
    have : δ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ0.le (not_lt.1 hc)
    linarith
  have ht : 1000 ≤ t := by nlinarith [mul_le_mul_of_nonneg_right hδ1 ht0.le]
  have hK0 : 0 < K := by linarith
  have hs0 : 0 < s := by linarith
  have hsq2 : 1 ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by norm_num)
  have hlog40 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  -- `4β ≤ (s/t) δ`
  have h1 : 4 * β ≤ s / t * δ := by
    have e : 4 * ((t * s ^ 2 + 1) / t ^ 3) = 4 * s ^ 2 / t ^ 2 + 4 / t ^ 3 := by
      field_simp
    have a1 : 4 * s ^ 2 / t ^ 2 ≤ s / t * (δ / 2) := by
      rw [div_le_iff₀ (by positivity)]
      have : s / t * (δ / 2) * t ^ 2 = s * (δ * t) / 2 := by field_simp
      rw [this]; nlinarith
    have a2 : 4 / t ^ 3 ≤ s / t * (δ / 2) := by
      rw [div_le_iff₀ (by positivity)]
      have : s / t * (δ / 2) * t ^ 3 = s * (δ * t) * t / 2 := by field_simp
      rw [this]
      have : 100 * 1 ≤ (δ * t) * s := mul_le_mul htδ hs (by norm_num) (by positivity)
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hβ (by norm_num : (0 : ℝ) ≤ 4)]
  have h2 : 1 / t ^ 3 ≤ s / t * δ := by
    rw [div_le_iff₀ (by positivity)]
    have : s / t * δ * t ^ 3 = s * (δ * t) * t := by field_simp
    rw [this]
    have : 100 * 1 ≤ (δ * t) * s := mul_le_mul htδ hs (by norm_num) (by positivity)
    nlinarith
  have h3 : √(2 * Λ / t ^ 3) ≤ s / t * (√2 + δ) := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
    have e1 : (s / t * (√2 + δ)) ^ 2 * t ^ 3 = s ^ 2 * t * (√2 + δ) ^ 2 := by field_simp
    have e2 : (√2 + δ) ^ 2 = 2 + 2 * √2 * δ + δ ^ 2 := by
      rw [add_sq, sq_sqrt (by norm_num)]
    have e : (s / t * (√2 + δ)) ^ 2 * t ^ 3 = s ^ 2 * t * (2 + 2 * √2 * δ + δ ^ 2) := by
      rw [e1, e2]
    rw [e]
    have : 100 ≤ s ^ 2 * (δ * t) := by nlinarith [one_le_pow₀ hs (n := 2)]
    nlinarith [mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ s ^ 2 * t * δ)]
  have h6 : 6 ≤ K * (s / t * δ) := by
    have : K * (s / t * δ) = (K / t) * (δ * s) := by field_simp
    rw [this]
    have : 1 ≤ K / t := by rw [le_div_iff₀ ht0]; linarith
    nlinarith
  have hQ : J * log 4 ≤ K * (s / t) * (√2 + 4 * δ) * log 4 := by
    gcongr
    calc J ≤ 6 + K * (4 * β + 1 / t ^ 3 + √(2 * Λ / t ^ 3)) := hJ
      _ ≤ K * (s / t * δ) + K * (s / t * δ + s / t * δ + s / t * (√2 + δ)) := by
          gcongr
      _ = K * (s / t) * (√2 + 4 * δ) := by ring
  have hF : 7 / 10 - δ ≤ 1 - 3 * (1 / 10) - 1 / K - 4 / t ^ 3 := by
    have a1 : 1 / K ≤ δ / 2 := by
      rw [div_le_iff₀ hK0]; nlinarith [mul_le_mul_of_nonneg_left hKt hδ0.le]
    have a2 : 4 / t ^ 3 ≤ δ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1000 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
      nlinarith
    linarith
  have hM0 : 0 ≤ M := by rw [hMK]; positivity
  calc (7 / 10 - δ) / ((√2 + 4 * δ) * log 4) * (H * t ^ 4 / s) =
        (7 / 10 - δ) * H * M / (K * (s / t) * (√2 + 4 * δ) * log 4) := by
        rw [hMK]; field_simp
    _ ≤ _ := div_le_div₀ (mul_nonneg (mul_nonneg (by linarith) hH.le) hM0)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hH.le) hM0)
        (mul_pos hJ0 hlog40) hQ

/-- **Range III with the paper's constant**: for `δ ∈ (0, 1/10]` and `t` large
in terms of `δ`, `P(x, h) ≥ (0.7 - δ)/((√2 + 4δ) log 4) · g`, `g = h t⁴ / s`. -/
theorem range3_sharp {h x : ℕ} {t s δ : ℝ} (h16 : 16 ≤ h) (hx : h < x) (hℓ : log h = t ^ 3)
    (ht : 10 ≤ t) (hs : 1 ≤ s) (hst : s ^ 3 ≤ t)
    (hlo : t ^ 4 ≤ log ((x - 1 : ℕ) : ℝ)) (hhi : log (log ((x - 1 : ℕ) : ℝ)) ≤ t * s ^ 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (htδ : 100 ≤ δ * t) (hsδ : 6 ≤ δ * s)
    (hsδ' : 8 * s ≤ δ * t) :
    (7 / 10 - δ) / ((√2 + 4 * δ) * log 4) * (h * t ^ 4 / s) ≤ runLargestPrime x h := by
  obtain ⟨K, J, β, Λ, M, hKt, hMK, hJ0, hJ, hβ, hΛ, hP⟩ :=
    range3_theoremA_bound_ts h16 hx hℓ ht hs hst hlo hhi
  have hH : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  exact (range3_sharp_of_theoremA_bound hs hH hδ0 hδ1 htδ hsδ hsδ' hKt hMK hJ0 hJ hβ hΛ).trans hP.le

/-- Range IV, the core estimate: `P(x, h) ≥ c_ST h ℓ L₂*/log L₂*`. -/
theorem range4_core {cST : ℝ} (hcST : 0 < cST)
    (hST : ∀ n h : ℕ, exp (exp (exp 1)) < n → 2 ≤ h → (h : ℝ) ≤ exp (log (log n) ^ (3 : ℝ)) →
      cST * h * (log (log n) / log (log (log n))) * (log h + log (log (log n))) ≤
        largestPrimeFactor (∏ i ∈ Icc 1 h, (n + i)))
    {h x : ℕ} {t s : ℝ} (h2 : 2 ≤ h) (hx : h < x) (hℓ : log h = t ^ 3) (ht : 3 ≤ t)
    (hs : 1 ≤ s) (hhi : t * s ^ 2 ≤ log (log ((x - 1 : ℕ) : ℝ))) :
    cST * h * (t * s ^ 2 / log (t * s ^ 2)) * t ^ 3 ≤ runLargestPrime x h := by
  have hx1 : 1 ≤ x := by omega
  have he3 : exp 1 < 3 := by have := exp_one_lt_d9; norm_num at this; linarith
  have hts2 : t ≤ t * s ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hs)
  have hLs3 : 3 ≤ t * s ^ 2 := by linarith
  have hnR : (2 : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ x - 1)
  have hlogn : 0 < log ((x - 1 : ℕ) : ℝ) := log_pos (by linarith)
  have hn_big : exp (exp (exp 1)) < ((x - 1 : ℕ) : ℝ) := by
    rw [← lt_log_iff_exp_lt (by linarith), ← lt_log_iff_exp_lt hlogn]
    linarith
  set L₂ := log (log ((x - 1 : ℕ) : ℝ)) with hL₂
  have hhexp : (h : ℝ) ≤ exp (L₂ ^ (3 : ℝ)) := by
    rw [show L₂ ^ (3 : ℝ) = L₂ ^ 3 by norm_num]
    have : t ^ 3 ≤ L₂ ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc (h : ℝ) = exp (log h) := (exp_log (by positivity)).symm
      _ ≤ _ := exp_le_exp.2 (by rw [hℓ]; exact this)
  have hP := hST (x - 1) h hn_big h2 hhexp
  rw [prod_Icc_sub_one_add_eq hx1, ← hL₂] at hP
  have hlogL₂ : 1 < log L₂ := by rw [lt_log_iff_exp_lt (by linarith)]; linarith
  have hlogLs : 0 < log (t * s ^ 2) := log_pos (by linarith)
  have hmono : t * s ^ 2 / log (t * s ^ 2) ≤ L₂ / log L₂ := by
    have := Real.log_div_self_antitoneOn (Set.mem_Ici.2 (by linarith : exp 1 ≤ t * s ^ 2))
      (Set.mem_Ici.2 (by linarith : exp 1 ≤ L₂)) hhi
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
    rw [div_le_div_iff₀ hlogLs (by linarith)]
    linarith
  have hlogL₂0 : 0 < log L₂ := by linarith
  calc cST * h * (t * s ^ 2 / log (t * s ^ 2)) * t ^ 3 ≤
        cST * h * (L₂ / log L₂) * (log h + log L₂) := by
        have h2 : t ^ 3 ≤ log h + log L₂ := by rw [hℓ]; linarith
        have h3 : (0 : ℝ) ≤ cST * h := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hmono h3) h2 (by positivity)
          (mul_nonneg h3 (div_nonneg (by linarith) hlogL₂0.le))
    _ ≤ runLargestPrime x h := hP

/-- **Range IV**: Shorey–Tijdeman with `A = 3`, `n = x - 1`. -/
theorem range4 {cST : ℝ} (hcST : 0 < cST)
    (hST : ∀ n h : ℕ, exp (exp (exp 1)) < n → 2 ≤ h → (h : ℝ) ≤ exp (log (log n) ^ (3 : ℝ)) →
      cST * h * (log (log n) / log (log (log n))) * (log h + log (log (log n))) ≤
        largestPrimeFactor (∏ i ∈ Icc 1 h, (n + i)))
    {h x : ℕ} {t s : ℝ} (h2 : 2 ≤ h) (hx : h < x) (hℓ : log h = t ^ 3) (ht : 3 ≤ t)
    (hs : 1 ≤ s) (hts : log t = s ^ 3 / 3)
    (hhi : t * s ^ 2 ≤ log (log ((x - 1 : ℕ) : ℝ))) :
    cST * (h * t ^ 4 / (3 * s)) ≤ runLargestPrime x h := by
  have hP := range4_core hcST hST h2 hx hℓ ht hs hhi
  have hts2 : t ≤ t * s ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hs)
  have hlogLs : 0 < log (t * s ^ 2) := log_pos (by linarith)
  have hlogLs_le : log (t * s ^ 2) ≤ 3 * s ^ 3 := by
    rw [log_mul (by positivity) (by positivity), log_pow, hts]
    have := log_le_sub_one_of_pos (by linarith : 0 < s)
    push_cast
    nlinarith
  have hratio : t / (3 * s) ≤ t * s ^ 2 / log (t * s ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hlogLs]
    have := mul_le_mul_of_nonneg_left hlogLs_le (by linarith : (0 : ℝ) ≤ t)
    have e : t * s ^ 2 * (3 * s) = t * (3 * s ^ 3) := by ring
    rw [e]; exact this
  calc cST * (h * t ^ 4 / (3 * s)) = cST * h * (t / (3 * s)) * t ^ 3 := by
        field_simp
    _ ≤ cST * h * (t * s ^ 2 / log (t * s ^ 2)) * t ^ 3 := by gcongr
    _ ≤ runLargestPrime x h := hP

/-- **Range IV with the paper's constant**: `log L₂* = (1/3 + o(1)) log ℓ`
gives `P(x, h) ≥ c_ST (3 - 3ε) g` once `ε s² ≥ 6`, `g = h t⁴ / s`. -/
theorem range4_sharp {cST : ℝ} (hcST : 0 < cST)
    (hST : ∀ n h : ℕ, exp (exp (exp 1)) < n → 2 ≤ h → (h : ℝ) ≤ exp (log (log n) ^ (3 : ℝ)) →
      cST * h * (log (log n) / log (log (log n))) * (log h + log (log (log n))) ≤
        largestPrimeFactor (∏ i ∈ Icc 1 h, (n + i)))
    {h x : ℕ} {t s ε : ℝ} (h2 : 2 ≤ h) (hx : h < x) (hℓ : log h = t ^ 3) (ht : 3 ≤ t)
    (hs : 1 ≤ s) (hts : log t = s ^ 3 / 3) (hε : 0 < ε) (hεs : 6 ≤ ε * s ^ 2)
    (hhi : t * s ^ 2 ≤ log (log ((x - 1 : ℕ) : ℝ))) :
    cST * (3 - 3 * ε) * (h * t ^ 4 / s) ≤ runLargestPrime x h := by
  have hP := range4_core hcST hST h2 hx hℓ ht hs hhi
  have hts2 : t ≤ t * s ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hs)
  have hlogLs : 0 < log (t * s ^ 2) := log_pos (by linarith)
  have hs0 : 0 < s := by linarith
  have hlogLs_le : log (t * s ^ 2) ≤ s ^ 3 / 3 * (1 + ε) := by
    rw [log_mul (by positivity) (by positivity), log_pow, hts]
    have h1 : log s ≤ s := by linarith [log_le_sub_one_of_pos hs0]
    have h2 : 6 * s ≤ ε * s ^ 3 := by nlinarith
    push_cast
    nlinarith
  have hratio : (3 - 3 * ε) * (t / s) ≤ t * s ^ 2 / log (t * s ^ 2) := by
    have h1 : (3 - 3 * ε) * (t / s) ≤ 3 / (1 + ε) * (t / s) := by
      gcongr
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    refine h1.trans ?_
    rw [le_div_iff₀ hlogLs]
    calc 3 / (1 + ε) * (t / s) * log (t * s ^ 2) ≤
          3 / (1 + ε) * (t / s) * (s ^ 3 / 3 * (1 + ε)) := by gcongr
      _ = t * s ^ 2 := by field_simp
  have hg : 0 ≤ cST * h * t ^ 3 := by positivity
  calc cST * (3 - 3 * ε) * (h * t ^ 4 / s) = cST * h * ((3 - 3 * ε) * (t / s)) * t ^ 3 := by
        field_simp
    _ ≤ cST * h * (t * s ^ 2 / log (t * s ^ 2)) * t ^ 3 := by gcongr
    _ ≤ runLargestPrime x h := hP

end LargePrimeGaps
