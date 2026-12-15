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
public import LeanPool.LargePrimeGaps.Section5.Ranges

/-!
# Theorem 1.1

`runLargestPrime_lower_bound`: given `BHP`, `Sander` and `ST76`, there are `c > 0` and `h₀` such
that for all `h ≥ h₀` and `x > h`, `P(x, h) ≥ min (x, c h (log h)^{4/3} / (log₂ h)^{1/3})`.

The proof is the case split of §5.2 (coverage: outside ranges I and II, `log (x - 1) > ℓ^{4/3}`,
so `x` lies in range III or IV), with `c = min (1/88, c_ST/3)`. The four numerical conditions
"for large `h`" on `t = ℓ^{1/3}` hold eventually (`eventually_log_le`, `eventually_pow_le_exp`).
The paper's constant `c = min (1, 0.35, (3/2) c_ST(3))` is proved in
`Section5/PaperConstant.lean`.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real Filter

/-- `(log h)^{1/3} → ∞` as `h → ∞`. -/
theorem tendsto_cbrt_log :
    Tendsto (fun h : ℕ => log (h : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- `log t ≤ ε t` for large `t`. -/
theorem eventually_log_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ in atTop, log t ≤ ε * t := by
  filter_upwards [isLittleO_log_id_atTop.def hε, eventually_ge_atTop 1] with t h1 h2
  rwa [Real.norm_of_nonneg (log_nonneg h2), id, Real.norm_of_nonneg (by linarith)] at h1

/-- `t⁴ ≤ B e^{a t}` for large `t`. -/
theorem eventually_pow_le_exp {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, t ^ 4 ≤ B * exp (a * t) := by
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop 4 ha).def hB, eventually_ge_atTop 0]
    with t h1 h2
  rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (exp_pos _).le] at h1

/-- `(a^{1/3})^n = a^{n/3}`. -/
theorem rpow_third_pow {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (a ^ ((1 : ℝ) / 3)) ^ n = a ^ ((n : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; ring_nf

/-- **Theorem 1.1**, from Theorem A and the published inputs. -/
theorem runLargestPrime_lower_bound (hB : BHP) (hS : Sander) (hT : ST76) :
    ∃ c > (0 : ℝ), ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ x : ℕ, h < x →
      min (x : ℝ) (c * h * log h ^ ((4 : ℝ) / 3) / log (log h) ^ ((1 : ℝ) / 3)) ≤
          runLargestPrime x h := by
  obtain ⟨y₀, hy⟩ := hB
  obtain ⟨δ, hδ, kS, c₇, hc₇, C, hC, hSan⟩ := hS 1 le_rfl (1 / 2) (by norm_num)
  obtain ⟨cST, hcST, hST⟩ := hT 3 (by norm_num)
  have hc0 : 0 < min (1 / 88 : ℝ) (cST / 3) := lt_min (by norm_num) (by positivity)
  have ev_t : ∀ᶠ t : ℝ in atTop, 10 ≤ t ∧ 96 * log t ≤ δ ^ 2 * t ∧
      t ^ 4 ≤ C / 2 * exp (c₇ * t / 32) ∧ 3 * log t ≤ t := by
    filter_upwards [eventually_ge_atTop 10, eventually_log_le (ε := δ ^ 2 / 96) (by positivity),
      eventually_pow_le_exp (B := C / 2) (a := c₇ / 32) (by positivity) (by positivity),
      eventually_log_le (ε := 1 / 3) (by norm_num)] with t h1 h2 h3 h4
    refine ⟨h1, by linarith, by rwa [show c₇ * t / 32 = c₇ / 32 * t by ring], by linarith⟩
  have ev_h : ∀ᶠ h : ℕ in atTop, (10 ≤ log (h : ℝ) ^ ((1 : ℝ) / 3) ∧
      96 * log (log (h : ℝ) ^ ((1 : ℝ) / 3)) ≤ δ ^ 2 * log (h : ℝ) ^ ((1 : ℝ) / 3) ∧
      (log (h : ℝ) ^ ((1 : ℝ) / 3)) ^ 4 ≤ C / 2 * exp (c₇ * log (h : ℝ) ^ ((1 : ℝ) / 3) / 32) ∧
      3 * log (log (h : ℝ) ^ ((1 : ℝ) / 3)) ≤ log (h : ℝ) ^ ((1 : ℝ) / 3)) ∧
      max (max 2048 y₀) (kS + 2) ≤ h :=
    (tendsto_cbrt_log.eventually ev_t).and (eventually_ge_atTop _)
  obtain ⟨h₀, hh₀⟩ := eventually_atTop.1 ev_h
  refine ⟨min (1 / 88) (cST / 3), hc0, h₀, fun h hh x hx => ?_⟩
  obtain ⟨⟨ht10, hδt, hexp, hlogt⟩, hhmax⟩ := hh₀ h hh
  have h2048 : 2048 ≤ h := by omega
  have hy₀ : y₀ ≤ h := by omega
  have hkS : kS + 1 < h := by omega
  set c := min (1 / 88 : ℝ) (cST / 3) with hc
  have hc88 : c ≤ 1 / 88 := min_le_left _ _
  have hcST3 : c ≤ cST / 3 := min_le_right _ _
  set ℓ := log (h : ℝ) with hℓdef
  set t := ℓ ^ ((1 : ℝ) / 3) with htdef
  set s := log ℓ ^ ((1 : ℝ) / 3) with hsdef
  have hℓ0 : 0 ≤ ℓ := log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
  have hℓ : ℓ = t ^ 3 := by rw [htdef, rpow_third_pow hℓ0]; norm_num
  have hℓ43 : ℓ ^ ((4 : ℝ) / 3) = t ^ 4 := by rw [htdef, rpow_third_pow hℓ0]; norm_num
  have ht3 : (1000 : ℝ) ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht10 3]
  have he3 : exp 1 < 3 := by have := exp_one_lt_d9; norm_num at this; linarith
  have hlogℓ1 : 1 ≤ log ℓ := by rw [le_log_iff_exp_le (by linarith)]; linarith
  have hs3 : log ℓ = s ^ 3 := by rw [hsdef, rpow_third_pow (by linarith)]; norm_num
  have hs1 : 1 ≤ s := one_le_rpow hlogℓ1 (by norm_num)
  have hlt : log t = s ^ 3 / 3 := by
    rw [← hs3, hℓ, log_pow]; push_cast; ring
  have hst : s ^ 3 ≤ t := by linarith
  have hs0 : 0 < s := by linarith
  rw [hℓ43]
  have hg : 0 ≤ (h : ℝ) * t ^ 4 / s := by positivity
  by_cases h1 : x ^ 2 ≤ 4 * h ^ 3
  · exact (min_le_left _ _).trans (range1 hy hy₀ h2048 hx h1)
  rw [not_le] at h1
  refine (min_le_right _ _).trans ?_
  by_cases h2 : log (x : ℝ) ≤ t ^ 4 + 1
  · have hP := range2 hδ hc₇ hC hSan hkS hx h1 hℓ (by linarith) hδt hexp h2
    calc c * h * t ^ 4 / s ≤ (h : ℝ) * t ^ 4 / 1 := by
          rw [mul_assoc, mul_div_assoc]
          exact (mul_le_of_le_one_left hg (by linarith)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hs1)
      _ = h * t ^ 4 := div_one _
      _ ≤ runLargestPrime x h := hP
  rw [not_le] at h2
  have hxR : (h : ℝ) < x := by exact_mod_cast hx
  have hHR : (2048 : ℝ) ≤ h := by exact_mod_cast h2048
  have hx1R : ((x - 1 : ℕ) : ℝ) = x - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hlo : t ^ 4 < log ((x - 1 : ℕ) : ℝ) := by
    have : log ((x : ℝ) / 2) ≤ log ((x - 1 : ℕ) : ℝ) :=
      log_le_log (by linarith) (by rw [hx1R]; linarith)
    rw [log_div (by linarith) (by norm_num)] at this
    linarith [log_two_le_one]
  by_cases h3 : log (log ((x - 1 : ℕ) : ℝ)) ≤ t * s ^ 2
  · have hP := range3 (by omega) hx hℓ ht10 hs1 hst hlo h3
    calc c * h * t ^ 4 / s = c * ((h : ℝ) * t ^ 4 / s) := by ring
      _ ≤ 1 / 88 * ((h : ℝ) * t ^ 4 / s) := mul_le_mul_of_nonneg_right hc88 hg
      _ = h * t ^ 4 / (88 * s) := by field_simp
      _ ≤ runLargestPrime x h := hP
  · rw [not_le] at h3
    have hP := range4 hcST hST (by omega) hx hℓ (by linarith) hs1 hlt h3.le
    calc c * h * t ^ 4 / s = c * ((h : ℝ) * t ^ 4 / s) := by ring
      _ ≤ cST / 3 * ((h : ℝ) * t ^ 4 / s) := mul_le_mul_of_nonneg_right hcST3 hg
      _ = cST * (h * t ^ 4 / (3 * s)) := by field_simp
      _ ≤ runLargestPrime x h := hP

end LargePrimeGaps
