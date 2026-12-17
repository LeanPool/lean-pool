/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.PermCap.PermanentCap
public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.ContinuousGoodSet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Explicit finite-order permanent caps and top-eigenvalue caps

This file proves the explicit uniform permanent caps and top-eigenvalue caps used by the
explicit dominance theorems for `N₀ = 10^240` and `N₀ = 10^132` (`paper/paper.tex`).

## Main statements

* `permanent_cap_0431`: for `n ≥ 10^132`, a bounded-box partition `p ⊢ n` of
  height `h` with `h² ≤ n`, all rows of length at least `h`, and width at most `C_* h` with
  `C_* = 1019/250`, if `per A < I_p(A)` then `log per A < 0.574 √n log n`.
* `permanent_cap_0423`: the same for `n ≥ 10^100` with the constant `0.70`.
* `eigenvalue_le_pow_0423`: for `n ≥ 10^240`, if `log per A < 0.70 √n log n` then every
  eigenvalue of `A` is at most `n^{0.51}`.
* `eigenvalue_le_pow_0431`: for `n ≥ 10^132`, if `log per A < 0.574 √n log n` then every
  eigenvalue of `A` is at most `n^{0.525}`.

## Implementation notes

The cap follows the permanent-cap method of `paper/paper.tex`, at `ρ = 7/8`,
`M₁ = (875/4076) √n` (so that `W M₁ / n ≤ 7/8` when the width is at most `C_* √n`), the
intermediate threshold `M₀ = √n / 2^40` and the localized-Gaussian parameter `t = n^{-1/4}`.

* The row-square sum satisfies `β₂ √n ≤ 2.1804`, by the pointwise inequality
  `(λ_i - h)(C_* h - λ_i) ≥ 0` and the maximum of `(C_* + 1) u - C_* u³` over `u ≥ 0`.
* Eigenvalues `α_j ≤ 8` are controlled by `log_permanent_ge_mid_range_0431`; eigenvalues in
  `(8, M₀]` by `log_permanent_ge_upper_tail` at `L_thr = 2`; both contribute at most `10^{-7} P`.
* Eigenvalues above `M₀` are controlled by `log_permanent_ge_localizedGaussian`, with rate
  at least `log n / 4 - 40 log 2 - 5/3` on `(M₀, M₁]` and `log n / 4 - 1.539 - 5/3` above `M₁`.
-/

public section

open Finset Matrix Set
open scoped ComplexOrder

namespace Lieb

section SharpCap

/-! ### Elementary numerical bounds -/

/-- Sixth-order Taylor lower bound for `exp` on `[0, ∞)`. -/
private theorem exp_ge_taylor6 {s : ℝ} (hs : 0 ≤ s) :
    1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / 720 ≤ Real.exp s := by
  have h := Real.sum_le_exp_of_nonneg hs 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- An upper bound on a logarithm from the Taylor lower bound on `exp` around `1`. -/
private theorem log_le_of_taylor {y b : ℝ} (hy : 0 < y) (hb : 1 ≤ b)
    (h : y ≤ 2.7182818283 * (1 + (b - 1) + (b - 1) ^ 2 / 2 + (b - 1) ^ 3 / 6 +
      (b - 1) ^ 4 / 24 + (b - 1) ^ 5 / 120 + (b - 1) ^ 6 / 720)) :
    Real.log y ≤ b := by
  rw [Real.log_le_iff_le_exp hy]
  have he := Real.exp_one_gt_d9
  have ht := exp_ge_taylor6 (sub_nonneg.2 hb)
  have e : Real.exp b = Real.exp 1 * Real.exp (b - 1) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  refine h.trans (mul_le_mul he.le ht (by positivity) (Real.exp_pos 1).le)

/-- `log 2 < 0.6931471808` as a quotient of integers. -/
private theorem log_two_lt' : Real.log 2 < 6931471808 / 10 ^ 10 := by
  have := Real.log_two_lt_d9
  norm_num at this ⊢
  linarith

/-- `log 10 > 2.30249`, from `10³ = 2¹⁰ · (1000/1024)`. -/
private theorem log_ten_gt : (230249 / 100000 : ℝ) < Real.log 10 := by
  have h1 : Real.log (1000 : ℝ) = 10 * Real.log 2 + Real.log (1000 / 1024) := by
    rw [show (1000 : ℝ) = 2 ^ 10 * (1000 / 1024) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h2 : Real.log (1000 : ℝ) = 3 * Real.log 10 := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1000 / 1024 by norm_num)
  have := Real.log_two_gt_d9
  norm_num at h3
  linarith

/-- `log n ≥ N log 10` once `10^N ≤ n`. -/
private theorem log_ge_of_pow_ten {n N : ℕ} (hn : 10 ^ N ≤ n) :
    (N : ℝ) * (230249 / 100000) ≤ Real.log n := by
  have hpos : (0 : ℝ) < (10 : ℝ) ^ N := by positivity
  have hcast : ((10 : ℝ) ^ N) ≤ n := by exact_mod_cast hn
  have h1 := Real.log_le_log hpos hcast
  rw [Real.log_pow] at h1
  have h2 := log_ten_gt
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- `√n ≥ 2^60` once `10^40 ≤ n`. -/
private theorem sqrt_ge_of_pow_ten {n N : ℕ} (hN : 40 ≤ N) (hn : 10 ^ N ≤ n) :
    (2 : ℝ) ^ 60 ≤ √(n : ℝ) := by
  have h1 : (10 : ℕ) ^ 40 ≤ 10 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have h2 : ((2 : ℝ) ^ 60) ^ 2 ≤ n := by
    have : ((2 ^ 60) ^ 2 : ℕ) ≤ n := le_trans (le_trans (by norm_num) h1) hn
    exact_mod_cast this
  rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
  exact h2

/-! ### The localized-Gaussian tail at `t = n^{-1/4}` -/

/-- **Localized-Gaussian tail at `t = n^{-1/4}`.** For `√n ≥ 1001²`,
`∑_{α_j > L} [(1 + α_j) log (1 + α_j) - α_j log n / 4 - (1 + γ) α_j]₊ ≤ log per A + 1.001 √n`. -/
private theorem gauss_tail_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i = 1) (hx : (1001 : ℝ) ^ 2 ≤ √(n : ℝ)) (L : ℝ) :
    ∑ j, (if L < hA.isHermitian.eigenvalues j then
        max 0 ((1 + hA.isHermitian.eigenvalues j) * Real.log (1 + hA.isHermitian.eigenvalues j) +
          hA.isHermitian.eigenvalues j * (-(Real.log n / 4)) -
            (1 + Real.eulerMascheroniConstant) * hA.isHermitian.eigenvalues j) else 0) ≤
      Real.log A.permanent.re + 1001 / 1000 * √(n : ℝ) := by
  have hx0 : 0 < √(n : ℝ) := lt_of_lt_of_le (by norm_num) hx
  have hn0 : (0 : ℝ) < n := Real.sqrt_pos.1 hx0
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = √(n : ℝ) := ⟨_, rfl⟩
  rw [← hxd] at hx hx0 ⊢
  have hxx : x * x = n := by rw [hxd]; exact Real.mul_self_sqrt hn0.le
  have hlogx : Real.log x = Real.log n / 2 := by rw [hxd, Real.log_sqrt hn0.le]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √x := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hx0
  have hss : s * s = x := by rw [hs]; exact Real.mul_self_sqrt hx0.le
  have hs1001 : 1001 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hx0.le]
    exact hx
  have hlogs : Real.log s = Real.log x / 2 := by rw [hs, Real.log_sqrt hx0.le]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = s⁻¹ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact inv_pos.mpr hs0
  have hts : t * s = 1 := by rw [ht]; exact inv_mul_cancel₀ hs0.ne'
  have ht1001 : 1001 * t ≤ 1 := by nlinarith
  have ht1 : t < 1 := by linarith
  have hlogt : Real.log t = -(Real.log n / 4) := by
    rw [ht, Real.log_inv, hlogs, hlogx]; ring
  have hnt : (n : ℝ) * t ^ 2 = x := by
    have e : (n : ℝ) * t ^ 2 = x * ((t * s) * (t * s)) := by rw [← hxx, ← hss]; ring
    rw [e, hts]; ring
  have hLG := log_permanent_ge_localizedGaussian hA hdiag ht0 ht1 L
  rw [hlogt] at hLG
  have hpath : -(1001 / 1000 * x) ≤ (n : ℝ) * (t + Real.log (1 - t)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - t by linarith)
    have h2 : (1 - t)⁻¹ ≤ 1 + t + 1001 / 1000 * t ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have e : (1 + t + 1001 / 1000 * t ^ 2) * (1 - t) =
          1 + t ^ 2 * (1 / 1000 - 1001 / 1000 * t) := by ring
      rw [e]
      have : 0 ≤ t ^ 2 * (1 / 1000 - 1001 / 1000 * t) :=
        mul_nonneg (sq_nonneg t) (by linarith)
      linarith
    have h3 : -(1001 / 1000 * t ^ 2) ≤ t + Real.log (1 - t) := by linarith
    have := mul_le_mul_of_nonneg_left h3 hn0.le
    linarith
  linarith

/-! ### The pointwise eigenvalue bound -/

/-- **Pointwise splitting of the generating-function error terms.** For one eigenvalue `a`,
the summand `k (min(a, M₁) - 1)² + [a > M₁] (W log (a / M₁) - (a - M₁))` is controlled by the
bulk summand on `a ≤ 8`, the upper-tail summand at `2 L_thr = 4`, and `r` times the
localized-Gaussian summand above `M₀`. -/
private theorem pointwise_cap {a k M₀ M₁ W r lt γ c' Aw : ℝ}
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hr : 0 ≤ r) (hM₀ : 8 ≤ M₀) (hM₀₁ : M₀ ≤ M₁)
    (hkM : k * M₁ ≤ 7364 / 10000) (hWA : W ≤ Aw * M₁) (hAw : 0 < Aw)
    (hc' : 0 < c') (hlogc : Real.log c' ≤ 1 - 1 / Aw) (hγ : γ < 2 / 3)
    (h0 : 7364 / 10000 ≤ r * (Real.log M₀ + lt - 5 / 3))
    (h1 : 7364 / 10000 + (Aw / c' - 1) ≤ r * (Real.log M₁ + lt - 5 / 3)) :
    k * (min a M₁ - 1) ^ 2 + (if M₁ < a then W * Real.log (a / M₁) - (a - M₁) else 0) ≤
      k * (if a ≤ 8 then (a - 1) ^ 2 else 0) +
        2 * k * M₀ * (if 2 * 2 < a then a - 2 * 2 else 0) +
        r * (if M₀ < a then
          max 0 ((1 + a) * Real.log (1 + a) + a * lt - (1 + γ) * a) else 0) := by
  set E := (1 + a) * Real.log (1 + a) + a * lt - (1 + γ) * a with hE
  have hG0 : 0 ≤ r * (if M₀ < a then max 0 E else 0) :=
    mul_nonneg hr (by split_ifs <;> simp)
  have hU0 : 0 ≤ 2 * k * M₀ * (if 2 * 2 < a then a - 2 * 2 else 0) :=
    mul_nonneg (by positivity) (by split_ifs with h <;> linarith)
  have hB0 : 0 ≤ k * (if a ≤ 8 then (a - 1) ^ 2 else 0) :=
    mul_nonneg hk (by split_ifs <;> positivity)
  -- the Gaussian rate for `a > M₀`
  have hErate : ∀ m : ℝ, 0 < m → m ≤ a → a * (Real.log m + lt - 5 / 3) ≤ E := by
    intro m hm hma
    have ha0 : 0 < a := lt_of_lt_of_le hm hma
    have hlm : Real.log m ≤ Real.log a := Real.log_le_log hm hma
    have hla : Real.log a ≤ Real.log (1 + a) := Real.log_le_log ha0 (by linarith)
    have hl0 : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
    have h1 : a * Real.log a ≤ (1 + a) * Real.log (1 + a) := by
      have := mul_le_mul_of_nonneg_left hla ha0.le
      nlinarith
    have h2 : a * Real.log m ≤ a * Real.log a := mul_le_mul_of_nonneg_left hlm ha
    have h3 : γ * a ≤ 2 / 3 * a := mul_le_mul_of_nonneg_right hγ.le ha
    rw [hE]
    nlinarith
  by_cases h8 : a ≤ 8
  · have hmin : min a M₁ = a := min_eq_left (by linarith)
    have hnot : ¬ M₁ < a := by linarith
    simp only [hmin, hnot, h8, ↓reduceIte, add_zero]
    linarith
  by_cases hM₀a : a ≤ M₀
  · have hmin : min a M₁ = a := min_eq_left (by linarith)
    have hnot : ¬ M₁ < a := by linarith
    have h4 : 2 * 2 < a := by linarith
    simp only [hmin, hnot, h8, h4, ↓reduceIte, add_zero, mul_zero, zero_add]
    have hsq : (a - 1) ^ 2 ≤ M₀ * (2 * (a - 2 * 2)) := by nlinarith
    have := mul_le_mul_of_nonneg_left hsq hk
    nlinarith
  have hM₀lt : M₀ < a := lt_of_not_ge hM₀a
  have hpos : 0 < a := by linarith
  have h4 : 2 * 2 < a := by linarith
  simp only [h8, hM₀lt, h4, ↓reduceIte, mul_zero, zero_add]
  have hGE : r * E ≤ r * max 0 E := mul_le_mul_of_nonneg_left (le_max_right _ _) hr
  have hU0' : 0 ≤ 2 * k * M₀ * (a - 2 * 2) := mul_nonneg (by positivity) (by linarith)
  by_cases hM₁a : a ≤ M₁
  · have hmin : min a M₁ = a := min_eq_left hM₁a
    have hnot : ¬ M₁ < a := not_lt.2 hM₁a
    simp only [hmin, hnot, ↓reduceIte, add_zero]
    have hsq : (a - 1) ^ 2 ≤ M₁ * a := by nlinarith
    have hk1 : k * (a - 1) ^ 2 ≤ 7364 / 10000 * a := by
      have h1 := mul_le_mul_of_nonneg_left hsq hk
      have h' := mul_le_mul_of_nonneg_right hkM ha
      have e : k * (M₁ * a) = k * M₁ * a := by ring
      linarith
    have hrate := hErate M₀ (by linarith) hM₀lt.le
    have : 7364 / 10000 * a ≤ r * (Real.log M₀ + lt - 5 / 3) * a :=
      mul_le_mul_of_nonneg_right h0 ha
    nlinarith
  · have hM₁lt : M₁ < a := lt_of_not_ge hM₁a
    have hmin : min a M₁ = M₁ := min_eq_right hM₁lt.le
    simp only [hmin, hM₁lt, ↓reduceIte]
    have hM₁0 : 0 < M₁ := by linarith
    have hsq : (M₁ - 1) ^ 2 ≤ M₁ * a := by nlinarith
    have hk1 : k * (M₁ - 1) ^ 2 ≤ 7364 / 10000 * a := by
      have h1 := mul_le_mul_of_nonneg_left hsq hk
      have h' := mul_le_mul_of_nonneg_right hkM ha
      have e : k * (M₁ * a) = k * M₁ * a := by ring
      linarith
    -- the truncation tail
    have hq : 0 < a / M₁ := div_pos hpos hM₁0
    have hlog0 : 0 ≤ Real.log (a / M₁) := Real.log_nonneg (by rw [le_div_iff₀ hM₁0]; linarith)
    have hlogq : Real.log (a / M₁) ≤ a / (c' * M₁) - 1 + Real.log c' := by
      have hq' : 0 < a / (c' * M₁) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hq'
      have e : Real.log (a / M₁) = Real.log (a / (c' * M₁)) + Real.log c' := by
        rw [← Real.log_mul hq'.ne' hc'.ne']
        congr 1
        field_simp
      linarith
    have hT1 : W * Real.log (a / M₁) ≤ Aw * M₁ * Real.log (a / M₁) :=
      mul_le_mul_of_nonneg_right hWA hlog0
    have hT2 : Aw * M₁ * Real.log (a / M₁) ≤ Aw * M₁ * (a / (c' * M₁) - 1 + Real.log c') :=
      mul_le_mul_of_nonneg_left hlogq (by positivity)
    have hT3 : Aw * M₁ * (a / (c' * M₁) - 1 + Real.log c') ≤ Aw / c' * a - M₁ := by
      have e : Aw * M₁ * (a / (c' * M₁) - 1 + Real.log c') =
          Aw / c' * a + Aw * M₁ * (Real.log c' - 1) := by
        field_simp
        ring
      rw [e]
      have h5 : Aw * M₁ * (Real.log c' - 1) ≤ Aw * M₁ * (-(1 / Aw)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : Aw * M₁ * (-(1 / Aw)) = -M₁ := by field_simp
      linarith
    have hrate := mul_le_mul_of_nonneg_left (hErate M₁ hM₁0 hM₁lt.le) hr
    have h6 : (7364 / 10000 + (Aw / c' - 1)) * a ≤ r * (Real.log M₁ + lt - 5 / 3) * a :=
      mul_le_mul_of_nonneg_right h1 ha
    have e3 : r * (a * (Real.log M₁ + lt - 5 / 3)) = r * (Real.log M₁ + lt - 5 / 3) * a := by
      ring
    have e4 : (7364 / 10000 + (Aw / c' - 1)) * a = 7364 / 10000 * a + Aw / c' * a - a := by ring
    linarith

/-! ### The numerical core -/

/-- The final linear combination of the permanent cap. -/
private theorem sharp_cap_numeric {P x ln k M₀ N Sb Su SG S l2 cP r L₀ : ℝ}
    (hP0 : 0 ≤ P) (hx : 2 ^ 60 ≤ x) (hk0 : 0 ≤ k)
    (hkx : k * x ≤ 15732 / 10000 * (21804 / 10000)) (hM₀ : M₀ = x / 2 ^ 40)
    (hmain : P < 1 / 2 * x * ln + l2 * x + N + S) (hl2 : l2 ≤ 18381 / 10000)
    (hN : N ≤ 15732 / 10000 * (21804 / 10000) * x)
    (hS : S ≤ k * Sb + 2 * k * M₀ * Su + r * SG)
    (hSb0 : 0 ≤ Sb) (hSb : Sb ≤ (1 + (8 - 1) ^ 2) / (19 / 500) * P)
    (hSu0 : 0 ≤ Su) (hSu : (1 / 12 : ℝ) * (8 / 1037) * Su ≤ P)
    (hSG : SG ≤ P + 1001 / 1000 * x) (hr0 : 0 ≤ r) (hln : L₀ ≤ ln)
    (hκ : 0 < 1 - 1 / 10 ^ 7 - r)
    (hcP : 0 ≤ (1 - 1 / 10 ^ 7 - r) * cP - 1 / 2)
    (hfin : (18381 / 10000 : ℝ) + 15732 / 10000 * (21804 / 10000) + r * (1001 / 1000) ≤
      ((1 - 1 / 10 ^ 7 - r) * cP - 1 / 2) * L₀) :
    P < cP * x * ln := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  set c₀ : ℝ := 15732 / 10000 * (21804 / 10000) with hc₀
  -- the bulk term
  have hb1 : k * Sb * x ≤ c₀ * ((1 + (8 - 1) ^ 2) / (19 / 500) * P) := by
    have h1 : k * Sb * x = (k * x) * Sb := by ring
    rw [h1]
    calc (k * x) * Sb ≤ c₀ * Sb := mul_le_mul_of_nonneg_right hkx hSb0
      _ ≤ _ := mul_le_mul_of_nonneg_left hSb (by positivity)
  have hb2 : k * Sb * 2 ^ 60 ≤ k * Sb * x := mul_le_mul_of_nonneg_left hx (by positivity)
  -- the shell term
  have hu1 : 2 * k * M₀ * Su * 2 ^ 40 = 2 * (k * x) * Su := by
    rw [hM₀]; field_simp
  have hu2 : 2 * (k * x) * Su ≤ 2 * c₀ * Su := by nlinarith
  have hu3 : Su ≤ 12 * (1037 / 8) * P := by nlinarith
  -- the Gaussian term
  have hg1 : r * SG ≤ r * P + r * (1001 / 1000) * x := by nlinarith
  have hc₀v : c₀ = 15732 / 10000 * (21804 / 10000) := hc₀
  have hmain2 : (1 - 1 / 10 ^ 7 - r) * P <
      1 / 2 * x * ln + (18381 / 10000 + c₀ + r * (1001 / 1000)) * x := by
    have hl2x : l2 * x ≤ 18381 / 10000 * x := mul_le_mul_of_nonneg_right hl2 hx0.le
    rw [hc₀v] at hb1 hu2 hN ⊢
    nlinarith
  have hfin' : (18381 / 10000 + c₀ + r * (1001 / 1000)) * x ≤
      ((1 - 1 / 10 ^ 7 - r) * cP - 1 / 2) * ln * x := by
    apply mul_le_mul_of_nonneg_right _ hx0.le
    rw [hc₀v]
    exact hfin.trans (mul_le_mul_of_nonneg_left hln hcP)
  have h3 : (1 - 1 / 10 ^ 7 - r) * P < (1 - 1 / 10 ^ 7 - r) * (cP * x * ln) := by
    have e : (1 - 1 / 10 ^ 7 - r) * (cP * x * ln) =
        1 / 2 * x * ln + ((1 - 1 / 10 ^ 7 - r) * cP - 1 / 2) * ln * x := by ring
    rw [e]
    linarith
  exact lt_of_mul_lt_mul_left h3 hκ.le

/-! ### The cap for bounded-box partitions of width at most `C_* h` -/

/-- **Sharp permanent cap, general form.** For `√n ≥ 2^60` and `log n ≥ L₀`, where the
rational conditions on `L₀`, `r` and `cP` hold, every bounded-box partition of width at most
`(1019/250) h` with `per A < I_p(A)` has `log per A < cP √n log n`. -/
private theorem sharp_cap_core {L₀ r cP : ℝ} (hr0 : 0 ≤ r)
    (hl0 : (7364 / 10000 : ℝ) ≤ r * (L₀ / 4 - 40 * (6931471808 / 10 ^ 10) - 5 / 3))
    (hl1 : (7364 / 10000 : ℝ) + ((1019 / 250) ^ 2 / (7 / 8) / (2575 / 1000) - 1) ≤
      r * (L₀ / 4 - 1539 / 1000 - 5 / 3))
    (hκ : 0 < 1 - 1 / 10 ^ 7 - r)
    (hcP : 0 ≤ (1 - 1 / 10 ^ 7 - r) * cP - 1 / 2)
    (hfin : (18381 / 10000 : ℝ) + 15732 / 10000 * (21804 / 10000) + r * (1001 / 1000) ≤
      ((1 - 1 / 10 ^ 7 - r) * cP - 1 / 2) * L₀)
    {n : ℕ} (hx : (2 : ℝ) ^ 60 ≤ √(n : ℝ)) (hL : L₀ ≤ Real.log n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n)
    (hrow : ∀ i < (YoungDiagram.ofPartition p).colLen 0,
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i)
    (hWh : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤
      (1019 / 250 : ℝ) * ((YoungDiagram.ofPartition p).colLen 0 : ℝ))
    (hlt : A.permanent.re < (normImmanant p A).re) :
    Real.log A.permanent.re < cP * √(n : ℝ) * Real.log n := by
  have hx0 : 0 < √(n : ℝ) := lt_of_lt_of_le (by norm_num) hx
  have hn0 : (0 : ℝ) < n := Real.sqrt_pos.1 hx0
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  -- the permanent and the immanant
  have hper1 : 1 ≤ A.permanent.re := one_le_permanent_of_corr hA hdiag
  have hP0 : 0 ≤ Real.log A.permanent.re := Real.log_nonneg hper1
  have hI0 : 0 < (normImmanant p A).re := lt_of_lt_of_le one_pos (hper1.trans hlt.le)
  have hPI : Real.log A.permanent.re < Real.log (normImmanant p A).re :=
    Real.log_lt_log (lt_of_lt_of_le one_pos hper1) hlt
  -- the height and the width
  have hxx : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hhx : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hn0.le, sq]
    exact_mod_cast hh
  have hWC : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ 1019 / 250 * √(n : ℝ) :=
    hWh.trans (mul_le_mul_of_nonneg_left hhx (by norm_num))
  -- the truncation level `M₁ = (875/4076) √n`
  obtain ⟨M₁, hM₁def⟩ : ∃ M₁ : ℝ, M₁ = 875 / 4076 * √(n : ℝ) := ⟨_, rfl⟩
  have hM₁1 : 1 < M₁ := by
    rw [hM₁def]
    have : (1 : ℝ) < 875 / 4076 * 2 ^ 60 := by norm_num
    linarith [mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 875 / 4076)]
  have hWρ : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) * M₁ / n ≤ 7 / 8 := by
    rw [div_le_iff₀ hn0]
    have hM₁0 : 0 ≤ M₁ := by linarith
    calc ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) * M₁ ≤ 1019 / 250 * √(n : ℝ) * M₁ :=
          mul_le_mul_of_nonneg_right hWC hM₁0
      _ = 7 / 8 * (√(n : ℝ) * √(n : ℝ)) := by rw [hM₁def]; ring
      _ = 7 / 8 * n := by rw [hxx]
  have hgen := log_normImmanant_le_genfun_bound hn1 hA hdiag p hh hrow hM₁1
    (by norm_num : (0 : ℝ) < 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1) hWρ hI0
  -- the constant `c_φ(7/8) = (3 log 2 - 7/8) / (7/8)²`
  have hc8 : Real.log (1 - 7 / 8 : ℝ) = -(3 * Real.log 2) := by
    rw [show (1 : ℝ) - 7 / 8 = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast
    ring
  generalize hcφdef : (-Real.log (1 - 7 / 8 : ℝ) - 7 / 8) / (7 / 8 : ℝ) ^ 2 = cφ at hgen
  rw [hc8] at hcφdef
  have hcφ0 : 0 ≤ cφ := by
    rw [← hcφdef]
    have := Real.log_two_gt_d9
    apply div_nonneg _ (by norm_num)
    linarith
  have hcφ1 : cφ ≤ 15732 / 10000 := by
    rw [← hcφdef, div_le_iff₀ (by norm_num)]
    have := Real.log_two_lt_d9
    norm_num
    linarith
  -- the row-square sum `β₂`
  have hsum : ∑ i ∈ range ((YoungDiagram.ofPartition p).colLen 0),
      ((YoungDiagram.ofPartition p).rowLen i : ℝ) = n := by
    rw [← Nat.cast_sum, ← YoungAux.card_eq_sum_rowLen _ le_rfl, YoungDiagram.card_ofPartition]
  have hsq : ∑ i ∈ range ((YoungDiagram.ofPartition p).colLen 0),
      ((YoungDiagram.ofPartition p).rowLen i : ℝ) ^ 2 ≤
        (1019 / 250 + 1) * ((YoungDiagram.ofPartition p).colLen 0 : ℝ) * n -
          1019 / 250 * ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ^ 3 := by
    set h : ℕ := (YoungDiagram.ofPartition p).colLen 0 with hhdef
    have hpt : ∀ i ∈ range h, ((YoungDiagram.ofPartition p).rowLen i : ℝ) ^ 2 ≤
        (1019 / 250 + 1) * (h : ℝ) * (YoungDiagram.ofPartition p).rowLen i -
          1019 / 250 * (h : ℝ) ^ 2 := by
      intro i hi
      have hi' : i < h := Finset.mem_range.1 hi
      have hlo : (h : ℝ) ≤ (YoungDiagram.ofPartition p).rowLen i := by
        exact_mod_cast hrow i hi'
      have hhi : ((YoungDiagram.ofPartition p).rowLen i : ℝ) ≤
          (YoungDiagram.ofPartition p).rowLen 0 := by
        exact_mod_cast (YoungDiagram.ofPartition p).rowLen_anti 0 i (Nat.zero_le _)
      have hhi' : ((YoungDiagram.ofPartition p).rowLen i : ℝ) ≤ 1019 / 250 * h :=
        hhi.trans hWh
      nlinarith [mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hhi')]
    calc _ ≤ ∑ i ∈ range h, ((1019 / 250 + 1) * (h : ℝ) *
          (YoungDiagram.ofPartition p).rowLen i - 1019 / 250 * (h : ℝ) ^ 2) := sum_le_sum hpt
      _ = (1019 / 250 + 1) * (h : ℝ) * n - 1019 / 250 * (h : ℝ) ^ 3 := by
        rw [sum_sub_distrib, ← mul_sum, hsum, sum_const, card_range, nsmul_eq_mul]
        ring
  generalize hβdef : (∑ i ∈ range ((YoungDiagram.ofPartition p).colLen 0),
      ((YoungDiagram.ofPartition p).rowLen i : ℝ) ^ 2) / (n : ℝ) ^ 2 = β₂ at hgen
  have hβ0 : 0 ≤ β₂ := by rw [← hβdef]; positivity
  have hβx : β₂ * √(n : ℝ) ≤ 21804 / 10000 := by
    set h : ℝ := ((YoungDiagram.ofPartition p).colLen 0 : ℝ)
    set x := √(n : ℝ)
    have hh0 : 0 ≤ h := Nat.cast_nonneg _
    have hcubic : (1019 / 250 + 1) * h * (x * x) - 1019 / 250 * h ^ 3 ≤
        21804 / 10000 * x ^ 3 := by
      have e : 21804 / 10000 * x ^ 3 - ((1019 / 250 + 1) * h * (x * x) - 1019 / 250 * h ^ 3) =
          1019 / 250 * (h - 6443 / 10000 * x) ^ 2 * (h + 2 * (6443 / 10000) * x) +
            (3 * (1019 / 250) * (6443 / 10000) ^ 2 - 1019 / 250 - 1) * h * (x * x) +
            (21804 / 10000 - 2 * (1019 / 250) * (6443 / 10000) ^ 3) * x ^ 3 := by ring
      have t1 : 0 ≤ 1019 / 250 * (h - 6443 / 10000 * x) ^ 2 * (h + 2 * (6443 / 10000) * x) :=
        by positivity
      have t2 : 0 ≤ (3 * (1019 / 250) * (6443 / 10000 : ℝ) ^ 2 - 1019 / 250 - 1) * h * (x * x) :=
        mul_nonneg (mul_nonneg (by norm_num) hh0) (by positivity)
      have t3 : 0 ≤ (21804 / 10000 - 2 * (1019 / 250) * (6443 / 10000 : ℝ) ^ 3) * x ^ 3 :=
        mul_nonneg (by norm_num) (by positivity)
      linarith
    rw [hxx] at hcubic
    rw [← hβdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e2 : (n : ℝ) ^ 2 = x ^ 3 * x := by rw [← hxx]; ring
    rw [e2]
    have := mul_le_mul_of_nonneg_right (hsq.trans hcubic) hx0.le
    linarith
  -- abbreviations
  set x := √(n : ℝ) with hxdef
  set α := hA.isHermitian.eigenvalues with hαdef
  set W : ℝ := ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) with hWdef
  set ln := Real.log n with hlndef
  set P := Real.log A.permanent.re with hPdef
  clear_value x ln
  have hlogx : Real.log x = ln / 2 := by rw [hxdef, Real.log_sqrt hn0.le, hlndef]
  -- the intermediate threshold `M₀ = √n / 2^40`
  obtain ⟨M₀, hM₀def⟩ : ∃ M₀ : ℝ, M₀ = x / 2 ^ 40 := ⟨_, rfl⟩
  have hM₀8 : 8 ≤ M₀ := by
    rw [hM₀def, le_div_iff₀ (by norm_num)]
    linarith
  have hM₀₁ : M₀ ≤ M₁ := by
    rw [hM₀def, hM₁def, div_le_iff₀ (by norm_num)]
    nlinarith
  have hlogM₀ : Real.log M₀ = ln / 2 - 40 * Real.log 2 := by
    rw [hM₀def, Real.log_div hx0.ne' (by norm_num), Real.log_pow, hlogx]
    push_cast
    ring
  have hlogM₁ : Real.log M₁ = ln / 2 - Real.log (4076 / 875) := by
    rw [hM₁def, Real.log_mul (by norm_num) hx0.ne', hlogx,
      show (875 / 4076 : ℝ) = (4076 / 875)⁻¹ by norm_num, Real.log_inv]
    ring
  have hlogC : Real.log (4076 / 875 : ℝ) ≤ 1539 / 1000 :=
    log_le_of_taylor (by norm_num) (by norm_num) (by norm_num)
  have hl2pi : Real.log (2 * Real.pi) ≤ 18381 / 10000 := by
    have hpi := Real.pi_lt_d6
    have h2pi : 2 * Real.pi ≤ 2 * 3.141593 := by linarith
    exact (Real.log_le_log (by positivity) h2pi).trans
      (log_le_of_taylor (by norm_num) (by norm_num) (by norm_num))
  -- the constant `c' = 2.575 ≤ e (1 - 1/A)`
  have hlogc : Real.log (2575 / 1000 : ℝ) ≤ 1 - 1 / ((1019 / 250) ^ 2 / (7 / 8)) := by
    have he := Real.exp_one_gt_d9
    have he0 := Real.exp_pos 1
    have h1 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 2575 / 1000 / Real.exp 1 by positivity)
    rw [Real.log_div (by norm_num) he0.ne', Real.log_exp] at h1
    have h2 : 2575 / 1000 / Real.exp 1 ≤ 2575 / 1000 / 2.7182818283 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) he.le
    have h3 : (2575 / 1000 : ℝ) / 2.7182818283 ≤ 1 - 1 / ((1019 / 250) ^ 2 / (7 / 8)) := by
      norm_num
    linarith
  -- the pointwise bound and its sum
  have hk0 : 0 ≤ cφ * β₂ := mul_nonneg hcφ0 hβ0
  have hkx : cφ * β₂ * x ≤ 15732 / 10000 * (21804 / 10000) := by
    rw [mul_assoc]
    exact mul_le_mul hcφ1 hβx (by positivity) (by norm_num)
  have hkM : cφ * β₂ * M₁ ≤ 7364 / 10000 := by
    rw [hM₁def]
    have : cφ * β₂ * (875 / 4076 * x) = 875 / 4076 * (cφ * β₂ * x) := by ring
    rw [this]
    linarith
  have hWA : W ≤ (1019 / 250) ^ 2 / (7 / 8) * M₁ := by
    rw [hM₁def]
    have : (1019 / 250 : ℝ) ^ 2 / (7 / 8) * (875 / 4076 * x) = 1019 / 250 * x := by ring
    rw [this]
    exact hWC
  have hlog2 := log_two_lt'
  have h0' : (7364 / 10000 : ℝ) ≤ r * (Real.log M₀ + -(ln / 4) - 5 / 3) := by
    refine hl0.trans (mul_le_mul_of_nonneg_left ?_ hr0)
    rw [hlogM₀]
    linarith only [hlog2, hL]
  have h1' : (7364 / 10000 : ℝ) + ((1019 / 250) ^ 2 / (7 / 8) / (2575 / 1000) - 1) ≤
      r * (Real.log M₁ + -(ln / 4) - 5 / 3) := by
    refine hl1.trans (mul_le_mul_of_nonneg_left ?_ hr0)
    rw [hlogM₁]
    linarith only [hlogC, hL]
  have hαnn : ∀ j, 0 ≤ α j := hA.eigenvalues_nonneg
  have hSum : cφ * β₂ * ∑ j, (min (α j) M₁ - 1) ^ 2 +
      ∑ j, (if M₁ < α j then W * Real.log (α j / M₁) - (α j - M₁) else 0) ≤
      cφ * β₂ * ∑ j, (if α j ≤ 8 then (α j - 1) ^ 2 else 0) +
        2 * (cφ * β₂) * M₀ * ∑ j, (if 2 * 2 < α j then α j - 2 * 2 else 0) +
        r * ∑ j, (if M₀ < α j then max 0 ((1 + α j) * Real.log (1 + α j) +
          α j * (-(ln / 4)) - (1 + Real.eulerMascheroniConstant) * α j) else 0) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_le_sum fun j _ => pointwise_cap (hαnn j) hk0 hr0 hM₀8 hM₀₁ hkM hWA
      (by norm_num) (by norm_num) hlogc Real.eulerMascheroniConstant_lt_two_thirds h0' h1'
  -- the three permanent lower bounds
  have hSb := log_permanent_ge_mid_range_0431 hA hdiag (M := 8) (by norm_num)
  have hSb0 : 0 ≤ ∑ j, (if α j ≤ 8 then (α j - 1) ^ 2 else 0) :=
    sum_nonneg fun j _ => by split_ifs <;> positivity
  have hUT := log_permanent_ge_upper_tail hA hdiag (L_thr := 2) (by norm_num)
  have hSu0 : 0 ≤ ∑ j, (if 2 * 2 < α j then α j - 2 * 2 else 0) :=
    sum_nonneg fun j _ => by split_ifs with h <;> linarith only [h]
  have hg : (8 / 1037 : ℝ) ≤ Real.log (1 + 8 / 1029 * (2 - 1)) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + 8 / 1029 * (2 - 1) by norm_num)
    norm_num at this ⊢
    linarith only [this]
  have hSu : (1 / 12 : ℝ) * (8 / 1037) * ∑ j, (if 2 * 2 < α j then α j - 2 * 2 else 0) ≤ P := by
    refine le_trans ?_ hUT
    exact mul_le_mul_of_nonneg_right (by linarith only [hg]) hSu0
  have hx' : (1001 : ℝ) ^ 2 ≤ √(n : ℝ) := by
    rw [← hxdef]; exact le_trans (by norm_num) hx
  have hSG := gauss_tail_bound hA hdiag hx' M₀
  rw [← hxdef, ← hlndef] at hSG
  have hN : (n : ℝ) * cφ * β₂ ≤ 15732 / 10000 * (21804 / 10000) * x := by
    have e : (n : ℝ) * cφ * β₂ = cφ * β₂ * x * x := by rw [← hxx]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hkx hx0.le
  exact sharp_cap_numeric hP0 hx hk0 hkx hM₀def
    (lt_of_lt_of_le hPI (hgen.trans_eq (add_assoc _ _ _))) hl2pi
    hN hSum hSb0 hSb hSu0 hSu hSG hr0 hL hκ hcP hfin

/-! ### The explicit caps -/

/-- **Uniform sharp permanent cap for `n ≥ 10^132`**. Let `p ⊢ n` be a
bounded-box partition of height `h` with `h² ≤ n`, all rows of length at least `h`, and width
at most `C_* h` with `C_* = 1019/250`. If `per A < I_p(A)` for an `n × n` correlation matrix
`A`, then `log per A < 0.574 √n log n`. -/
theorem permanent_cap_0431 {n : ℕ} (hn : 10 ^ 132 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n)
    (hrow : ∀ i < (YoungDiagram.ofPartition p).colLen 0,
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i)
    (hWh : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤
      (1019 / 250 : ℝ) * ((YoungDiagram.ofPartition p).colLen 0 : ℝ))
    (hlt : A.permanent.re < (normImmanant p A).re) :
    Real.log A.permanent.re < (574 / 1000 : ℝ) * Real.sqrt n * Real.log n := by
  have hL : (3039 / 10 : ℝ) ≤ Real.log n :=
    le_trans (by norm_num) (log_ge_of_pow_ten hn)
  exact sharp_cap_core (L₀ := 3039 / 10) (r := 978 / 10000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (sqrt_ge_of_pow_ten (by norm_num) hn)
    hL A hA hdiag p hh hrow hWh hlt

/-- **Uniform permanent cap for `n ≥ 10^100`**. Under the hypotheses of
`permanent_cap_0431` with `n ≥ 10^100`, `log per A < 0.70 √n log n`. -/
theorem permanent_cap_0423 {n : ℕ} (hn : 10 ^ 100 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 * (YoungDiagram.ofPartition p).colLen 0 ≤ n)
    (hrow : ∀ i < (YoungDiagram.ofPartition p).colLen 0,
      (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen i)
    (hWh : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤
      (1019 / 250 : ℝ) * ((YoungDiagram.ofPartition p).colLen 0 : ℝ))
    (hlt : A.permanent.re < (normImmanant p A).re) :
    Real.log A.permanent.re < (7 / 10 : ℝ) * Real.sqrt n * Real.log n := by
  have hL : (230 : ℝ) ≤ Real.log n :=
    le_trans (by norm_num) (log_ge_of_pow_ten hn)
  exact sharp_cap_core (L₀ := 230) (r := 131 / 1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (sqrt_ge_of_pow_ten (by norm_num) hn)
    hL A hA hdiag p hh hrow hWh hlt

/-! ### Top-eigenvalue caps -/

/-- **Top-eigenvalue cap, general form.** If `√n ≥ 2^60`, `log n ≥ L₀`, `θ > 0`, and
`log per A < cP √n log n`, where `(1 + θ L₀) ((1/4 + θ) L₀ - 5/3) ≥ cP L₀ + 1.001` and the
derivative condition below hold, then every eigenvalue of `A` is at most `n^{1/2 + θ}`. -/
private theorem eigenvalue_le_pow_core {L₀ cP θ : ℝ} (hθ : 0 < θ)
    (hR : 0 ≤ (1 / 4 + θ) * L₀ - 5 / 3)
    (hnum : cP * L₀ + 1001 / 1000 ≤ (1 + θ * L₀) * ((1 / 4 + θ) * L₀ - 5 / 3))
    (hmono : cP ≤ θ * ((1 / 4 + θ) * L₀ - 5 / 3) + (1 / 4 + θ) * (1 + θ * L₀))
    {n : ℕ} (hx : (2 : ℝ) ^ 60 ≤ √(n : ℝ)) (hL : L₀ ≤ Real.log n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (hP : Real.log A.permanent.re < cP * Real.sqrt n * Real.log n) :
    ∀ j : Fin n, hA.isHermitian.eigenvalues j ≤ (n : ℝ) ^ (1 / 2 + θ) := by
  intro j
  have hx0 : 0 < √(n : ℝ) := lt_of_lt_of_le (by norm_num) hx
  have hn0 : (0 : ℝ) < n := Real.sqrt_pos.1 hx0
  by_contra hj
  rw [not_le] at hj
  have hSG := gauss_tail_bound hA hdiag (le_trans (by norm_num) hx) ((n : ℝ) ^ (1 / 2 + θ) / 2)
  have hpow : (n : ℝ) ^ (1 / 2 + θ) = √(n : ℝ) * Real.exp (θ * Real.log n) := by
    rw [Real.rpow_add hn0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0 θ, mul_comm θ]
  have hpow0 : 0 < (n : ℝ) ^ (1 / 2 + θ) := Real.rpow_pos_of_pos hn0 _
  have hlogpow : Real.log ((n : ℝ) ^ (1 / 2 + θ)) = (1 / 2 + θ) * Real.log n :=
    Real.log_rpow hn0 _
  set α := hA.isHermitian.eigenvalues with hαdef
  set x := √(n : ℝ) with hxdef
  set ln := Real.log n with hlndef
  have hαpos : 0 < α j := hpow0.trans hj
  have hLj : (n : ℝ) ^ (1 / 2 + θ) / 2 < α j := by linarith
  set E := (1 + α j) * Real.log (1 + α j) + α j * (-(ln / 4)) -
    (1 + Real.eulerMascheroniConstant) * α j with hE
  have hsingle : E ≤ ∑ k, (if (n : ℝ) ^ (1 / 2 + θ) / 2 < α k then
      max 0 ((1 + α k) * Real.log (1 + α k) + α k * (-(ln / 4)) -
        (1 + Real.eulerMascheroniConstant) * α k) else 0) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => if (n : ℝ) ^ (1 / 2 + θ) / 2 < α k
      then max 0 ((1 + α k) * Real.log (1 + α k) + α k * (-(ln / 4)) -
        (1 + Real.eulerMascheroniConstant) * α k) else 0)
      (fun k _ => by split_ifs <;> simp) (Finset.mem_univ j))
    simp only [hLj, ↓reduceIte]
    exact le_max_right _ _
  -- the rate of the large eigenvalue
  have hlogα : (1 / 2 + θ) * ln ≤ Real.log (α j) := by
    rw [← hlogpow]; exact Real.log_le_log hpow0 hj.le
  have hlog1 : Real.log (α j) ≤ Real.log (1 + α j) := Real.log_le_log hαpos (by linarith)
  have hl0 : 0 ≤ Real.log (1 + α j) := Real.log_nonneg (by linarith)
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hE1 : α j * ((1 / 4 + θ) * ln - 5 / 3) ≤ E := by
    rw [hE]
    have h1 : α j * Real.log (α j) ≤ (1 + α j) * Real.log (1 + α j) := by
      have := mul_le_mul_of_nonneg_left hlog1 hαpos.le
      nlinarith
    have h2 : α j * ((1 / 2 + θ) * ln) ≤ α j * Real.log (α j) :=
      mul_le_mul_of_nonneg_left hlogα hαpos.le
    have h3 : Real.eulerMascheroniConstant * α j ≤ 2 / 3 * α j :=
      mul_le_mul_of_nonneg_right hγ.le hαpos.le
    nlinarith
  -- the size of the large eigenvalue
  have hexp : 1 + θ * ln ≤ Real.exp (θ * ln) := by
    have := Real.add_one_le_exp (θ * ln); linarith
  have hrate0 : 0 ≤ (1 / 4 + θ) * ln - 5 / 3 := by
    have : (1 / 4 + θ) * L₀ ≤ (1 / 4 + θ) * ln :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    linarith
  have hαx : x * (1 + θ * ln) ≤ α j := by
    rw [hpow] at hj
    exact le_trans (mul_le_mul_of_nonneg_left hexp hx0.le) hj.le
  have hE2 : x * ((1 + θ * ln) * ((1 / 4 + θ) * ln - 5 / 3)) ≤ E := by
    have := mul_le_mul_of_nonneg_right hαx hrate0
    nlinarith
  -- the polynomial inequality in `ln ≥ L₀`
  have hpoly : cP * ln + 1001 / 1000 ≤ (1 + θ * ln) * ((1 / 4 + θ) * ln - 5 / 3) := by
    have hd : 0 ≤ ln - L₀ := by linarith
    have e : (1 + θ * ln) * ((1 / 4 + θ) * ln - 5 / 3) - (cP * ln + 1001 / 1000) =
        ((1 + θ * L₀) * ((1 / 4 + θ) * L₀ - 5 / 3) - (cP * L₀ + 1001 / 1000)) +
          (ln - L₀) * (θ * ((1 / 4 + θ) * L₀ - 5 / 3) + (1 / 4 + θ) * (1 + θ * L₀) - cP) +
          θ * (1 / 4 + θ) * (ln - L₀) ^ 2 := by ring
    have t2 : 0 ≤ (ln - L₀) *
        (θ * ((1 / 4 + θ) * L₀ - 5 / 3) + (1 / 4 + θ) * (1 + θ * L₀) - cP) :=
      mul_nonneg hd (by linarith)
    have t3 : 0 ≤ θ * (1 / 4 + θ) * (ln - L₀) ^ 2 := by positivity
    linarith
  have hfin := mul_le_mul_of_nonneg_left hpoly hx0.le
  have e : x * (cP * ln + 1001 / 1000) = cP * x * ln + 1001 / 1000 * x := by ring
  linarith

/-- **Top-eigenvalue cap (`n ≥ 10^240`).** For `n ≥ 10^240`, if `log per A < 0.70 √n log n` then
every eigenvalue of `A` is at most `n^{0.51}`. -/
theorem eigenvalue_le_pow_0423 {n : ℕ} (hn : 10 ^ 240 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (hP : Real.log A.permanent.re < (7 / 10 : ℝ) * Real.sqrt n * Real.log n) :
    ∀ j : Fin n, hA.isHermitian.eigenvalues j ≤ (n : ℝ) ^ (51 / 100 : ℝ) := by
  have hL : (552 : ℝ) ≤ Real.log n := le_trans (by norm_num) (log_ge_of_pow_ten hn)
  have h := eigenvalue_le_pow_core (L₀ := 552) (θ := 1 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (sqrt_ge_of_pow_ten (by norm_num) hn) hL hA hdiag hP
  intro j
  have hj := h j
  rwa [show (1 / 2 + 1 / 100 : ℝ) = 51 / 100 by norm_num] at hj

/-- **Top-eigenvalue cap (`n ≥ 10^132`).** For `n ≥ 10^132`, if `log per A < 0.574 √n log n` then
every eigenvalue of `A` is at most `n^{0.525}`. -/
theorem eigenvalue_le_pow_0431 {n : ℕ} (hn : 10 ^ 132 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    (hP : Real.log A.permanent.re < (574 / 1000 : ℝ) * Real.sqrt n * Real.log n) :
    ∀ j : Fin n, hA.isHermitian.eigenvalues j ≤ (n : ℝ) ^ (525 / 1000 : ℝ) := by
  have hL : (3039 / 10 : ℝ) ≤ Real.log n := le_trans (by norm_num) (log_ge_of_pow_ten hn)
  have h := eigenvalue_le_pow_core (L₀ := 3039 / 10) (θ := 1 / 40) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (sqrt_ge_of_pow_ten (by norm_num) hn) hL hA hdiag hP
  intro j
  have hj := h j
  rwa [show (1 / 2 + 1 / 40 : ℝ) = 525 / 1000 by norm_num] at hj

end SharpCap

end Lieb
