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
public import LeanPool.LargePrimeGaps.Section5.Theorem11

/-!
# Theorem 1.1 with the paper's constant `c = min (1, 0.35, (3/2) c_ST(3))`

`runLargestPrime_lower_bound` proves Theorem 1.1 with some `c > 0`; here the four ranges are proved
with the constants of §5.2. Write `g = h (log h)^{4/3} / (log₂ h)^{1/3}`; `ST76A A c_ST` is the
conclusion of `ST76` for one `A` and one constant, so that `c_ST(3)` can be named.

* `range12_const` (ranges I and II): `P(x, h) ≥ min (x, g)` for large `h`;
* `range3_asymp` (range III): `P(x, h) ≥ (0.7/(√2 log 4) - η) g` for every `η > 0`;
* `range4_asymp` (range IV): `P(x, h) ≥ (3 c_ST(3) - η) g` for every `η > 0`;
* `runLargestPrime_lower_bound_of_cST` (Conclusion of §5.2): `P(x, h) ≥ min (x, c g)` with
  `c = min (1, 0.35, (3/2) c_ST)`, for every `c_ST > 0` for which `ST76A 3 c_ST` holds;
  `runLargestPrime_lower_bound_paper_constant` packages it with `ST76`.

`0.35 < 0.7/(√2 log 4) = 0.35704…` (`rangeIII_const_ge_035`) and `(3/2) c_ST < 3 c_ST` leave room
for the `o(1)` terms.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real Filter

/-- The conclusion of `ST76` for one exponent `A` and one constant `c_ST`. -/
def ST76A (A cST : ℝ) : Prop :=
  ∀ n h : ℕ, exp (exp (exp 1)) < n → 2 ≤ h → (h : ℝ) ≤ exp (log (log n) ^ A) →
    cST * h * (log (log n) / log (log (log n))) * (log h + log (log (log n))) ≤
      largestPrimeFactor (∏ i ∈ Icc 1 h, (n + i))

/-- `ST76` with `A = 3` provides a constant `c_ST(3)`. -/
theorem ST76.exists_A3 (hT : ST76) : ∃ cST > (0 : ℝ), ST76A 3 cST := hT 3 (by norm_num)

/-- `t = ℓ^{1/3}` and `s = (log ℓ)^{1/3}` for `ℓ = log h`. -/
theorem cbrt_log_identities {h : ℕ} (ht : 10 ≤ log (h : ℝ) ^ ((1 : ℝ) / 3)) :
    log (h : ℝ) = (log (h : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ∧
    log (h : ℝ) ^ ((4 : ℝ) / 3) = (log (h : ℝ) ^ ((1 : ℝ) / 3)) ^ 4 ∧
    1 ≤ log (log (h : ℝ)) ^ ((1 : ℝ) / 3) ∧
    log (log (h : ℝ) ^ ((1 : ℝ) / 3)) = (log (log (h : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 / 3 ∧
    log (log (h : ℝ)) ^ ((2 : ℝ) / 3) = (log (log (h : ℝ)) ^ ((1 : ℝ) / 3)) ^ 2 := by
  set ℓ := log (h : ℝ) with hℓdef
  set t := ℓ ^ ((1 : ℝ) / 3) with htdef
  set s := log ℓ ^ ((1 : ℝ) / 3) with hsdef
  have hℓ0 : 0 ≤ ℓ := Real.log_natCast_nonneg h
  have hℓ : ℓ = t ^ 3 := by rw [htdef, rpow_third_pow hℓ0]; norm_num
  have hℓ43 : ℓ ^ ((4 : ℝ) / 3) = t ^ 4 := by rw [htdef, rpow_third_pow hℓ0]; norm_num
  have ht3 : (1000 : ℝ) ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have he3 : exp 1 < 3 := by have := exp_one_lt_d9; norm_num at this; linarith
  have hlogℓ1 : 1 ≤ log ℓ := by rw [le_log_iff_exp_le (by linarith)]; linarith
  have hs3 : log ℓ = s ^ 3 := by rw [hsdef, rpow_third_pow (by linarith)]; norm_num
  refine ⟨hℓ, hℓ43, one_le_rpow hlogℓ1 (by norm_num), ?_, ?_⟩
  · rw [← hs3, hℓ, log_pow]; push_cast; ring
  · rw [hsdef, rpow_third_pow (by linarith)]; norm_num

/-- For every `η > 0` there is `δ ∈ (0, 1/10]` with
`(0.7 - δ)/((√2 + 4δ) log 4) ≥ 0.7/(√2 log 4) - η` (continuity at `δ = 0`). -/
theorem exists_delta_rangeIII_const {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧
    7 / 10 / (√2 * log 4) - η ≤ (7 / 10 - δ) / ((√2 + 4 * δ) * log 4) := by
  have hlog4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hc : ContinuousAt (fun δ : ℝ => (7 / 10 - δ) / ((√2 + 4 * δ) * log 4)) 0 := by
    have hnum : Continuous (fun δ : ℝ => 7 / 10 - δ) := continuous_const.sub continuous_id
    have hden : Continuous (fun δ : ℝ => (√2 + 4 * δ) * log 4) :=
      (continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const
    refine hnum.continuousAt.div hden.continuousAt ?_
    simp only [mul_zero, add_zero]
    exact (mul_pos (Real.sqrt_pos.2 (by norm_num)) hlog4).ne'
  have h0 : (fun δ : ℝ => (7 / 10 - δ) / ((√2 + 4 * δ) * log 4)) 0 = 7 / 10 / (√2 * log 4) := by
    simp
  have hev := hc.eventually (lt_mem_nhds (show 7 / 10 / (√2 * log 4) - η <
    (fun δ : ℝ => (7 / 10 - δ) / ((√2 + 4 * δ) * log 4)) 0 by rw [h0]; linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (ε / 2) (1 / 10), by positivity, min_le_right _ _, (hball ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- `0.35 ≤ (0.7 - 1/1000)/((√2 + 4/1000) log 4)`. -/
theorem rangeIII_const_ge_035 :
    (35 / 100 : ℝ) ≤ (7 / 10 - 1 / 1000) / ((√2 + 4 * (1 / 1000)) * log 4) := by
  have hs : √2 < 14143 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ √2 := sqrt_nonneg _
  have hl : log (4 : ℝ) < 2 * 0.6931471808 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := log_two_lt_d9; push_cast; linarith
  have hl0 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have : (√2 + 4 * (1 / 1000)) * log 4 ≤ (14143 / 10000 + 4 / 1000) * (2 * 0.6931471808) :=
    mul_le_mul (by linarith) hl.le hl0.le (by norm_num)
  nlinarith

/-- **Ranges I and II with constant 1**: for large `h`, every `x > h`
with `x ≤ 2 h^{3/2}` or `log x ≤ (log h)^{4/3} + 1` has `P(x, h) ≥ min(x, g)`. -/
theorem range12_const (hB : BHP) (hS : Sander) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ x : ℕ, h < x →
      ((x : ℝ) ≤ 2 * (h : ℝ) ^ ((3 : ℝ) / 2) ∨ log (x : ℝ) ≤ log h ^ ((4 : ℝ) / 3) + 1) →
      min (x : ℝ) (h * log h ^ ((4 : ℝ) / 3) / log (log h) ^ ((1 : ℝ) / 3)) ≤
          runLargestPrime x h := by
  obtain ⟨y₀, hy⟩ := hB
  obtain ⟨δ, hδ, kS, c₇, hc₇, C, hC, hSan⟩ := hS 1 le_rfl (1 / 2) (by norm_num)
  have ev_t : ∀ᶠ t : ℝ in atTop, 10 ≤ t ∧ 96 * log t ≤ δ ^ 2 * t ∧
      t ^ 4 ≤ C / 2 * exp (c₇ * t / 32) := by
    filter_upwards [eventually_ge_atTop 10, eventually_log_le (ε := δ ^ 2 / 96) (by positivity),
      eventually_pow_le_exp (B := C / 2) (a := c₇ / 32) (by positivity) (by positivity)]
      with t h1 h2 h3
    exact ⟨h1, by linarith, by rwa [show c₇ * t / 32 = c₇ / 32 * t by ring]⟩
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.1 ((tendsto_cbrt_log.eventually ev_t).and
    (eventually_ge_atTop (max (max 2048 y₀) (kS + 2))))
  refine ⟨h₀, fun h hh x hx hI => ?_⟩
  obtain ⟨⟨ht10, hδt, hexp⟩, hhmax⟩ := hh₀ h hh
  obtain ⟨hℓ, hℓ43, hs1, -, -⟩ := cbrt_log_identities ht10
  set t := log (h : ℝ) ^ ((1 : ℝ) / 3)
  set s := log (log (h : ℝ)) ^ ((1 : ℝ) / 3)
  rw [hℓ43]
  have hH0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  by_cases h1 : x ^ 2 ≤ 4 * h ^ 3
  · exact (min_le_left _ _).trans (range1 hy (by omega) (by omega) hx h1)
  rw [not_le] at h1
  have h2 : log (x : ℝ) ≤ t ^ 4 + 1 := by
    rcases hI with hI | hI
    · exfalso
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      have e : ((h : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (h : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hH0]; norm_num
      have : (x : ℝ) ^ 2 ≤ 4 * (h : ℝ) ^ 3 := by
        rw [← e]; nlinarith [Real.rpow_nonneg hH0 ((3 : ℝ) / 2)]
      have h1R : 4 * (h : ℝ) ^ 3 < (x : ℝ) ^ 2 := by exact_mod_cast h1
      linarith
    · rwa [hℓ43] at hI
  refine (min_le_right _ _).trans ?_
  have hP := range2 hδ hc₇ hC hSan (by omega) hx h1 hℓ (by linarith) hδt hexp h2
  calc (h : ℝ) * t ^ 4 / s ≤ (h : ℝ) * t ^ 4 / 1 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hs1
    _ = h * t ^ 4 := div_one _
    _ ≤ runLargestPrime x h := hP

/-- **Range III with the paper's constant**: on range III
(`log (x-1) ≥ (log h)^{4/3}`, `log₂ (x-1) ≤ L₂*`), `P(x, h) ≥ (0.7/(√2 log 4) − η) g`. -/
theorem range3_asymp {η : ℝ} (hη : 0 < η) : ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ x : ℕ, h < x →
    log h ^ ((4 : ℝ) / 3) ≤ log ((x - 1 : ℕ) : ℝ) →
    log (log ((x - 1 : ℕ) : ℝ)) ≤ log h ^ ((1 : ℝ) / 3) * log (log h) ^ ((2 : ℝ) / 3) →
    (7 / 10 / (√2 * log 4) - η) * (h * log h ^ ((4 : ℝ) / 3) / log (log h) ^ ((1 : ℝ) / 3)) ≤
      runLargestPrime x h := by
  obtain ⟨δ, hδ0, hδ1, hδf⟩ := exists_delta_rangeIII_const hη
  have ev_t : ∀ᶠ t : ℝ in atTop, 1000 / δ ≤ t ∧ 24 * log t ≤ δ * t ∧
      (6 / δ) ^ 3 ≤ 3 * log t := by
    filter_upwards [eventually_ge_atTop (1000 / δ), eventually_log_le (ε := δ / 24) (by positivity),
      tendsto_log_atTop.eventually_ge_atTop ((6 / δ) ^ 3 / 3)] with t h1 h2 h3
    exact ⟨h1, by linarith, by linarith⟩
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.1 ((tendsto_cbrt_log.eventually ev_t).and
    (eventually_ge_atTop 16))
  refine ⟨h₀, fun h hh x hx hlo hhi => ?_⟩
  obtain ⟨⟨ht, hlogt, hs6⟩, h16⟩ := hh₀ h hh
  have htδ : 100 ≤ δ * log (h : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [div_le_iff₀ hδ0] at ht; linarith
  have ht10 : 10 ≤ log (h : ℝ) ^ ((1 : ℝ) / 3) := by nlinarith
  obtain ⟨hℓ, hℓ43, hs1, hlt, hs23⟩ := cbrt_log_identities ht10
  set t := log (h : ℝ) ^ ((1 : ℝ) / 3)
  set s := log (log (h : ℝ)) ^ ((1 : ℝ) / 3)
  rw [hℓ43] at hlo ⊢
  rw [hs23] at hhi
  rw [hlt] at hlogt hs6
  have hs6' : 6 / δ ≤ s :=
    (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by norm_num : (3 : ℕ) ≠ 0)).1
      (by linarith)
  have hsδ : 6 ≤ δ * s := by rw [div_le_iff₀ hδ0] at hs6'; linarith
  have hss : s ≤ s ^ 3 := le_self_pow₀ hs1 (by norm_num)
  have hst : s ^ 3 ≤ t := by nlinarith
  have hP := range3_sharp h16 hx hℓ ht10 hs1 hst hlo hhi hδ0 hδ1 htδ hsδ (by nlinarith)
  have hg : (0 : ℝ) ≤ h * t ^ 4 / s := by positivity
  exact (mul_le_mul_of_nonneg_right hδf hg).trans hP

/-- **Range IV with the paper's constant**: on range IV
(`log₂ (x-1) ≥ L₂*`), `P(x, h) ≥ (3 c_ST − η) g`, for any `c_ST` valid in `ST76` at `A = 3`. -/
theorem range4_asymp {cST : ℝ} (hcST : 0 < cST) (hT : ST76A 3 cST) {η : ℝ} (hη : 0 < η) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ x : ℕ, h < x →
    log h ^ ((1 : ℝ) / 3) * log (log h) ^ ((2 : ℝ) / 3) ≤ log (log ((x - 1 : ℕ) : ℝ)) →
    (3 * cST - η) * (h * log h ^ ((4 : ℝ) / 3) / log (log h) ^ ((1 : ℝ) / 3)) ≤
        runLargestPrime x h := by
  set ε := η / (3 * cST) with hε
  have hε0 : 0 < ε := by positivity
  have ev_t : ∀ᶠ t : ℝ in atTop, 10 ≤ t ∧ (6 / ε) ^ 3 ≤ 3 * log t := by
    filter_upwards [eventually_ge_atTop 10,
      tendsto_log_atTop.eventually_ge_atTop ((6 / ε) ^ 3 / 3)] with t h1 h2
    exact ⟨h1, by linarith⟩
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.1 ((tendsto_cbrt_log.eventually ev_t).and
    (eventually_ge_atTop 2))
  refine ⟨h₀, fun h hh x hx hhi => ?_⟩
  obtain ⟨⟨ht10, hs6⟩, h2⟩ := hh₀ h hh
  obtain ⟨hℓ, hℓ43, hs1, hlt, hs23⟩ := cbrt_log_identities ht10
  set t := log (h : ℝ) ^ ((1 : ℝ) / 3)
  set s := log (log (h : ℝ)) ^ ((1 : ℝ) / 3)
  rw [hℓ43] at ⊢
  rw [hs23] at hhi
  rw [hlt] at hs6
  have hs6' : 6 / ε ≤ s :=
    (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by norm_num : (3 : ℕ) ≠ 0)).1
      (by linarith)
  have hεs : 6 ≤ ε * s ^ 2 := by
    rw [div_le_iff₀ hε0] at hs6'
    nlinarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hs1 (by norm_num : (2 : ℕ) ≠ 0)) hε0.le]
  have hP := range4_sharp hcST hT h2 hx hℓ (by linarith) hs1 hlt hε0 hεs hhi
  have e : cST * (3 - 3 * ε) = 3 * cST - η := by rw [hε]; field_simp
  rw [e] at hP
  exact hP

/-- **Theorem 1.1 with the paper's constant**: `c = min(1, 0.35, (3/2) c_ST)`, for
every `c_ST > 0` for which the Shorey–Tijdeman bound holds with `A = 3`. -/
theorem runLargestPrime_lower_bound_of_cST (hB : BHP) (hS : Sander) {cST : ℝ} (hcST : 0 < cST)
    (hT : ST76A 3 cST) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ x : ℕ, h < x →
      min (x : ℝ) (min 1 (min (35 / 100) (3 / 2 * cST)) * h * log h ^ ((4 : ℝ) / 3) /
        log (log h) ^ ((1 : ℝ) / 3)) ≤ runLargestPrime x h := by
  obtain ⟨y₀, hy⟩ := hB
  obtain ⟨δ, hδ, kS, c₇, hc₇, C, hC, hSan⟩ := hS 1 le_rfl (1 / 2) (by norm_num)
  have ev_t : ∀ᶠ t : ℝ in atTop, 100000 ≤ t ∧ 96 * log t ≤ δ ^ 2 * t ∧
      t ^ 4 ≤ C / 2 * exp (c₇ * t / 32) ∧ 24000 * log t ≤ t ∧ (6000 : ℝ) ^ 3 ≤ 3 * log t := by
    filter_upwards [eventually_ge_atTop 100000,
      eventually_log_le (ε := δ ^ 2 / 96) (by positivity),
      eventually_pow_le_exp (B := C / 2) (a := c₇ / 32) (by positivity) (by positivity),
      eventually_log_le (ε := 1 / 24000) (by norm_num),
      tendsto_log_atTop.eventually_ge_atTop ((6000 : ℝ) ^ 3 / 3)] with t h1 h2 h3 h4 h5
    exact ⟨h1, by linarith, by rwa [show c₇ * t / 32 = c₇ / 32 * t by ring], by linarith,
      by linarith⟩
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.1 ((tendsto_cbrt_log.eventually ev_t).and
    (eventually_ge_atTop (max (max 2048 y₀) (kS + 2))))
  refine ⟨h₀, fun h hh x hx => ?_⟩
  obtain ⟨⟨ht5, hδt, hexp, hlogt, hs6⟩, hhmax⟩ := hh₀ h hh
  have ht10 : 10 ≤ log (h : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  obtain ⟨hℓ, hℓ43, hs1, hlt, -⟩ := cbrt_log_identities ht10
  set c := min 1 (min (35 / 100 : ℝ) (3 / 2 * cST)) with hc
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc35 : c ≤ 35 / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have hcS : c ≤ 3 / 2 * cST := (min_le_right _ _).trans (min_le_right _ _)
  set t := log (h : ℝ) ^ ((1 : ℝ) / 3)
  set s := log (log (h : ℝ)) ^ ((1 : ℝ) / 3)
  rw [hℓ43]
  rw [hlt] at hlogt hs6
  have hs6' : 6000 ≤ s :=
    (pow_le_pow_iff_left₀ (by norm_num) (by linarith) (by norm_num : (3 : ℕ) ≠ 0)).1
      (by linarith)
  have hss : s ≤ s ^ 3 := le_self_pow₀ hs1 (by norm_num)
  have hst : s ^ 3 ≤ t := by nlinarith
  have hs0 : 0 < s := by linarith
  have hg : 0 ≤ (h : ℝ) * t ^ 4 / s := by positivity
  have hcg : c * h * t ^ 4 / s = c * ((h : ℝ) * t ^ 4 / s) := by ring
  by_cases h1 : x ^ 2 ≤ 4 * h ^ 3
  · exact (min_le_left _ _).trans (range1 hy (by omega) (by omega) hx h1)
  rw [not_le] at h1
  refine (min_le_right _ _).trans ?_
  rw [hcg]
  by_cases h2 : log (x : ℝ) ≤ t ^ 4 + 1
  · have hP := range2 hδ hc₇ hC hSan (by omega) hx h1 hℓ (by linarith) hδt hexp h2
    calc c * ((h : ℝ) * t ^ 4 / s) ≤ 1 * ((h : ℝ) * t ^ 4 / 1) :=
          mul_le_mul hc1 (div_le_div_of_nonneg_left (by positivity) (by norm_num) hs1) hg
            (by norm_num)
      _ = h * t ^ 4 := by ring
      _ ≤ runLargestPrime x h := hP
  rw [not_le] at h2
  have hxR : (h : ℝ) < x := by exact_mod_cast hx
  have hHR : (2048 : ℝ) ≤ h := by exact_mod_cast (show 2048 ≤ h by omega)
  have hx1R : ((x - 1 : ℕ) : ℝ) = x - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hlo : t ^ 4 ≤ log ((x - 1 : ℕ) : ℝ) := by
    have : log ((x : ℝ) / 2) ≤ log ((x - 1 : ℕ) : ℝ) :=
      log_le_log (by linarith) (by rw [hx1R]; linarith)
    rw [log_div (by linarith) (by norm_num)] at this
    linarith [log_two_le_one]
  by_cases h3 : log (log ((x - 1 : ℕ) : ℝ)) ≤ t * s ^ 2
  · have hP := range3_sharp (δ := 1 / 1000) (by omega) hx hℓ ht10 hs1 hst hlo h3
      (by norm_num) (by norm_num) (by linarith) (by linarith) (by nlinarith)
    exact (mul_le_mul_of_nonneg_right (hc35.trans rangeIII_const_ge_035) hg).trans hP
  · rw [not_le] at h3
    have hP := range4_sharp (ε := 1 / 2) hcST hT (by omega) hx hℓ (by linarith) hs1 hlt
      (by norm_num) (by nlinarith) h3.le
    have e : cST * (3 - 3 * (1 / 2)) = 3 / 2 * cST := by ring
    rw [e] at hP
    exact (mul_le_mul_of_nonneg_right hcS hg).trans hP

/-- **Theorem 1.1 with the constant of §5.2** (Conclusion of §5.2): from
`BHP`, `Sander`, `ST76`, with `c_ST = c_ST(3)` given by `ST76`, `c = min(1, 0.35, (3/2) c_ST)`. -/
theorem runLargestPrime_lower_bound_paper_constant (hB : BHP) (hS : Sander) (hT : ST76) :
    ∃ cST > (0 : ℝ), ST76A 3 cST ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ x : ℕ, h < x →
      min (x : ℝ) (min 1 (min (35 / 100) (3 / 2 * cST)) * h * log h ^ ((4 : ℝ) / 3) /
        log (log h) ^ ((1 : ℝ) / 3)) ≤ runLargestPrime x h := by
  obtain ⟨cST, hcST, hT3⟩ := ST76.exists_A3 hT
  exact ⟨cST, hcST, hT3, runLargestPrime_lower_bound_of_cST hB hS hcST hT3⟩

end LargePrimeGaps
