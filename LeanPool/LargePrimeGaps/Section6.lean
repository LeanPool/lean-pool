/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module
import Mathlib.Data.Nat.Prime.Factorial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section5.Theorem11

/-!
# Corollary 1.2 (paper, §6)

`gap_function_upper_bound`: given `BHP`, `Sander` and `ST76`, there are `C, c > 0` and `k₀` such
that for every `k ≥ k₀`:

* (a) every `⌈C k (log₂ k)^{1/3} (log k)^{-4/3}⌉` consecutive integers `> k` include a multiple
  of a prime `> k`; hence `f_Sh(k)` and `f_E(k)` are finite and at most
  `2C k (log₂ k)^{1/3} / (log k)^{4/3}` (the implied constant of `≪` is `2C`);
* (b) `P(C(n, k)) ≥ min (n - k + 1, c k (log k)^{4/3} (log₂ k)^{-1/3})` for every `n ≥ 2k`.

`ceil_gap_length_bounds` is the arithmetic of the proof for `h = ⌈C k (log₂ k)^{1/3} (log
k)^{-4/3}⌉`, `C = max (1, 2/c)`, including `h ≤ k`, which the paper uses implicitly in (a).
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real Filter

/-- The arithmetic of Section 6, for
`h = ⌈C k (log₂ k)^{1/3} (log k)^{-4/3}⌉`. -/
theorem ceil_gap_length_bounds {c C : ℝ} {h₀ k : ℕ} (hc : 0 < c) (hC1 : 1 ≤ C) (hcC : 2 ≤ c * C)
    (hLT : max (max (2 * C) (2 * ((h₀ : ℝ) + 3))) (1 / c + 1) ≤ log (k : ℝ))
    (hlogL : log (log (k : ℝ)) ≤ 3 / 16 * log (k : ℝ)) (hk2 : 2 ≤ k) :
    h₀ ≤ ⌈C * k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3)⌉₊ ∧
    ⌈C * k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3)⌉₊ ≤ k ∧
    (⌈C * k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3)⌉₊ : ℝ) ≤
      2 * C * (k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3)) ∧
    (k : ℝ) < c * ⌈C * k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3)⌉₊ *
      log (⌈C * k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3)⌉₊ : ℝ) ^ ((4 : ℝ) / 3) /
      log (log (⌈C * k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3)⌉₊ : ℝ)) ^
        ((1 : ℝ) / 3) ∧
    (k : ℝ) < c * k * log k ^ ((4 : ℝ) / 3) / log (log k) ^ ((1 : ℝ) / 3) := by
  set L := log (k : ℝ) with hLdef
  have hL2C : 2 * C ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLT
  have hLh₀ : 2 * ((h₀ : ℝ) + 3) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLT
  have hLc : 1 / c + 1 ≤ L := le_trans (le_max_right _ _) hLT
  have hh₀0 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have hL6 : 6 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < k := by linarith
  set a := L ^ ((1 : ℝ) / 3) with ha
  set b := log L ^ ((1 : ℝ) / 3) with hb
  have ha3 : a ^ 3 = L := by rw [ha, rpow_third_pow hL0.le]; norm_num
  have hL43 : L ^ ((4 : ℝ) / 3) = a ^ 4 := by rw [ha, rpow_third_pow hL0.le]; norm_num
  have he3 : exp 1 < 3 := by have := exp_one_lt_d9; norm_num at this; linarith
  have hlogL1 : 1 ≤ log L := by rw [le_log_iff_exp_le hL0]; linarith
  have hb3 : b ^ 3 = log L := by rw [hb, rpow_third_pow (by linarith)]; norm_num
  have hb1 : 1 ≤ b := one_le_rpow hlogL1 (by norm_num)
  have ha0 : 0 < a := rpow_pos_of_pos hL0 _
  have ha3' : 0 < a ^ 3 := pow_pos ha0 3
  have hba : b ≤ a := by
    rw [← pow_le_pow_iff_left₀ (by linarith) ha0.le (by norm_num : (3 : ℕ) ≠ 0), ha3, hb3]
    have := log_le_sub_one_of_pos hL0; linarith
  rw [hL43]
  set G := C * k * b / a ^ 4 with hG
  have hloga : log a = log L / 3 := by rw [ha, log_rpow hL0]; ring
  have hka : 3 / 4 * L ≤ log (k / a ^ 4) := by
    rw [log_div hk0.ne' (by positivity), log_pow, hloga]; push_cast; linarith
  have hka' : exp (3 / 4 * L) ≤ k / a ^ 4 := by
    rw [← exp_log (by positivity : (0 : ℝ) < k / a ^ 4)]; exact exp_le_exp.2 hka
  have hexpL : 3 / 4 * L + 1 ≤ exp (3 / 4 * L) := add_one_le_exp _
  have hGk : k / a ^ 4 ≤ G := by
    rw [hG, show C * k * b / a ^ 4 = C * b * (k / a ^ 4) by ring]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hC1 hb1)
  have hGh₀ : (h₀ : ℝ) + 3 ≤ G := by linarith
  have hGk' : G ≤ k / 2 := by
    have h1 : b / a ^ 4 ≤ 1 / L := by
      rw [div_le_div_iff₀ (by positivity) hL0, ← ha3, one_mul,
        show a ^ 4 = a * a ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right hba ha3'.le
    have h2 : C * k * (1 / L) ≤ k / 2 := by
      rw [show C * k * (1 / L) = k * C / L by ring, div_le_div_iff₀ hL0 (by norm_num)]
      have := mul_le_mul_of_nonneg_left hL2C hk0.le
      linarith
    calc G = C * k * (b / a ^ 4) := by ring
      _ ≤ C * k * (1 / L) := by gcongr
      _ ≤ k / 2 := h2
  have hGhk : G ≤ ⌈G⌉₊ := Nat.le_ceil G
  have hhk_k : ⌈G⌉₊ ≤ k := Nat.ceil_le.2 (by linarith)
  have hhkR : (⌈G⌉₊ : ℝ) ≤ k := by exact_mod_cast hhk_k
  have hhk0 : (0 : ℝ) < ⌈G⌉₊ := by linarith
  have hloghk : 3 / 4 * L ≤ log (⌈G⌉₊ : ℝ) :=
    hka.trans (log_le_log (by positivity) (hGk.trans hGhk))
  have hloghkL : log (⌈G⌉₊ : ℝ) ≤ L := log_le_log hhk0 hhkR
  have hll0 : 0 < log (log (⌈G⌉₊ : ℝ)) := log_pos (by linarith)
  have hD : log (log (⌈G⌉₊ : ℝ)) ^ ((1 : ℝ) / 3) ≤ b :=
    rpow_le_rpow hll0.le (log_le_log (by linarith) hloghkL) (by norm_num)
  have hD0 : 0 < log (log (⌈G⌉₊ : ℝ)) ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hll0 _
  have hP4 : 9 / 16 * a ^ 4 ≤ log (⌈G⌉₊ : ℝ) ^ ((4 : ℝ) / 3) := by
    have h1 : (3 / 4 * L) ^ ((4 : ℝ) / 3) ≤ log (⌈G⌉₊ : ℝ) ^ ((4 : ℝ) / 3) :=
      rpow_le_rpow (by positivity) hloghk (by norm_num)
    rw [mul_rpow (by norm_num) hL0.le, hL43] at h1
    have h2 : (3 / 4 : ℝ) ^ (2 : ℝ) ≤ (3 / 4 : ℝ) ^ ((4 : ℝ) / 3) :=
      rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h3 : (3 / 4 : ℝ) ^ (2 : ℝ) = 9 / 16 := by norm_num
    have h4 := mul_le_mul_of_nonneg_right h2 (pow_pos ha0 4).le
    rw [h3] at h4
    linarith
  refine ⟨?_, hhk_k, ?_, ?_, ?_⟩
  · exact_mod_cast (show (h₀ : ℝ) ≤ ⌈G⌉₊ by linarith)
  · have := Nat.ceil_lt_add_one (show 0 ≤ G by linarith)
    rw [show 2 * C * (k * b / a ^ 4) = 2 * G by rw [hG]; ring]
    linarith
  · have hk1 : 9 / 8 * (k : ℝ) ≤ 9 / 16 * (c * C) * k := by
      have := mul_le_mul_of_nonneg_left hcC hk0.le
      linarith
    calc (k : ℝ) < 9 / 16 * (c * C) * k := by linarith
      _ = c * G * (9 / 16 * a ^ 4) / b := by rw [hG]; field_simp
      _ ≤ c * ⌈G⌉₊ * log (⌈G⌉₊ : ℝ) ^ ((4 : ℝ) / 3) / b := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hD0 hD
  · have h1 : L ≤ a ^ 4 / b := by
      rw [le_div_iff₀ (by linarith), ← ha3, show a ^ 4 = a ^ 3 * a by ring]
      exact mul_le_mul_of_nonneg_left hba ha3'.le
    have h2 : 1 < c * L := by
      have h3 : c * (1 / c + 1) = 1 + c := by field_simp
      have h4 := mul_le_mul_of_nonneg_left hLc hc.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c * k)
    have h6 : (k : ℝ) < c * L * k := by
      have := mul_lt_mul_of_pos_right h2 hk0
      linarith
    calc (k : ℝ) < c * L * k := h6
      _ = c * k * L := by ring
      _ ≤ c * k * (a ^ 4 / b) := h5
      _ = c * k * a ^ 4 / b := by ring

/-- **Corollary 1.2** (paper, §6), from Theorem 1.1. The
implied constant of `≪` in (a) is `2C`, with the threshold `k₀`. -/
theorem gap_function_upper_bound (hB : BHP) (hS : Sander) (hT : ST76) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (∀ x : ℕ, k < x →
        ∃ i < ⌈C * k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3)⌉₊,
          ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ x + i) ∧
      (shoreyGap k ≠ ⊤ ∧ ((shoreyGap k).toNat : ℝ) ≤
        2 * C * (k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3))) ∧
      (erdosGap k ≠ ⊤ ∧ ((erdosGap k).toNat : ℝ) ≤
        2 * C * (k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3))) ∧
      ∀ n : ℕ, 2 * k ≤ n → min ((n - k + 1 : ℕ) : ℝ)
        (c * k * log k ^ ((4 : ℝ) / 3) / log (log k) ^ ((1 : ℝ) / 3)) ≤
            largestPrimeFactor (n.choose k) := by
  obtain ⟨c, hc, h₀, hF⟩ := runLargestPrime_lower_bound hB hS hT
  have hC1 : (1 : ℝ) ≤ max 1 (2 / c) := le_max_left _ _
  have hcC : 2 ≤ c * max 1 (2 / c) := by
    have := le_max_right 1 (2 / c)
    rw [div_le_iff₀ hc] at this; linarith
  have ev : ∀ᶠ k : ℕ in atTop,
      (max (max (2 * max 1 (2 / c)) (2 * ((h₀ : ℝ) + 3))) (1 / c + 1) ≤ log (k : ℝ) ∧
        log (log (k : ℝ)) ≤ 3 / 16 * log (k : ℝ)) ∧ 2 ≤ k :=
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      ((eventually_ge_atTop _).and (eventually_log_le (by norm_num)))).and
      (eventually_ge_atTop 2)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ev
  refine ⟨max 1 (2 / c), by linarith, c, hc, k₀, fun k hk => ?_⟩
  obtain ⟨⟨hLT, hlogL⟩, hk2⟩ := hk₀ k hk
  obtain ⟨hh₀k, hhk_k, hfin, hbig, hbig'⟩ := ceil_gap_length_bounds hc hC1 hcC hLT hlogL hk2
  set hk := ⌈max 1 (2 / c) * k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3)⌉₊
    with hhk
  have hpart : ∀ x : ℕ, k < x → ∃ i < hk, ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ x + i := by
    intro x hx
    have hFx := hF hk hh₀k x (by omega)
    have hxk : (k : ℝ) < x := by exact_mod_cast hx
    have : (k : ℝ) < runLargestPrime x hk := lt_of_lt_of_le (lt_min hxk hbig) hFx
    exact exists_prime_of_lt_runLargestPrime (by exact_mod_cast this)
  refine ⟨hpart, ?_, ?_, ?_⟩
  · have hle := shoreyGap_le hpart
    refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle, le_trans ?_ hfin⟩
    exact_mod_cast ENat.toNat_le_of_le_natCast hle
  · have hle := erdosGap_le hpart
    refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle, le_trans ?_ hfin⟩
    exact_mod_cast ENat.toNat_le_of_le_natCast hle
  · intro n hn
    have hxk : k < n - k + 1 := by omega
    have hFk := hF k (hh₀k.trans hhk_k) (n - k + 1) hxk
    have hq : (k : ℝ) < runLargestPrime (n - k + 1) k :=
      lt_of_lt_of_le (lt_min (by exact_mod_cast hxk) hbig') hFk
    have hqN : k < largestPrimeFactor (∏ i ∈ range k, (n - k + 1 + i)) := by exact_mod_cast hq
    obtain ⟨hqp, hqd⟩ :=
      largestPrimeFactor_prime_dvd
          (show 0 < largestPrimeFactor (∏ i ∈ range k, (n - k + 1 + i)) by omega)
    set q := largestPrimeFactor (∏ i ∈ range k, (n - k + 1 + i)) with hqdef
    rw [prod_eq_factorial_mul_choose (show k ≤ n by omega)] at hqd
    have hnd : ¬ q ∣ k.factorial := fun hd => by
      have := (Nat.Prime.dvd_factorial hqp).1 hd; omega
    have hdc := ((Nat.Prime.dvd_mul hqp).1 hqd).resolve_left hnd
    have := le_largestPrimeFactor hqp hdc (Nat.choose_pos (by omega)).ne'
    calc _ ≤ (runLargestPrime (n - k + 1) k : ℝ) := hFk
      _ ≤ largestPrimeFactor (n.choose k) := by exact_mod_cast this

end LargePrimeGaps
