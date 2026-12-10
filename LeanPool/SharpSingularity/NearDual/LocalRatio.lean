/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.LocalDecomp

/-!
# Comparison of pattern weights between the `n`- and `N`-vertex models

A local pattern with `a` prescribed pairs and `k` exterior vertices has weight
`(n-s)_k / ∏_{i<a} (3n-2i-1)` in the `n`-vertex model. Against the `N = 16 s` model the ratio is
at most `2^{a+k} (N/n)^{a-k}` in the proof of estimate (10).
-/

@[expose] public section


namespace SharpSingularity

open Finset

/-- Factorwise: `3N - 2i - 1 ≤ (2N/n) (3n - 2i - 1)`. -/
theorem pair_factor_le {n N i : ℕ} (hn : 0 < n) (hi : 2 * i + 1 ≤ 3 * N) (hi' : 2 * (2 * i + 1) ≤ 3
    * n) :
    ((3 * N - 2 * i - 1 : ℕ) : ℝ) ≤ 2 * N / n * ((3 * n - 2 * i - 1 : ℕ) : ℝ) := by
  have hnat : n * (3 * N - 2 * i - 1) ≤ 2 * N * (3 * n - 2 * i - 1) := by
    obtain ⟨x, hx⟩ : ∃ x, 3 * N = x + (2 * i + 1) := ⟨3 * N - (2 * i + 1), by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, 3 * n = y + (2 * i + 1) := ⟨3 * n - (2 * i + 1), by omega⟩
    have e1 : 3 * N - 2 * i - 1 = x := by omega
    have e2 : 3 * n - 2 * i - 1 = y := by omega
    rw [e1, e2]
    have h1 := Nat.mul_le_mul_left N hi'
    nlinarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  have : ((n * (3 * N - 2 * i - 1) : ℕ) : ℝ) ≤ ((2 * N * (3 * n - 2 * i - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at this
  linarith

/-- Factorwise: `n - s - i ≤ (2n/N) (N - s - i)` for `i < 3s`, `N = 16 s ≤ n`. -/
theorem ext_factor_le {n N s i : ℕ} (hN : N = 16 * s) (hNn : N ≤ n) (hi : i < 3 * s) :
    ((n - s - i : ℕ) : ℝ) ≤ 2 * n / N * ((N - s - i : ℕ) : ℝ) := by
  have hs : 0 < s := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnat : N * (n - s - i) ≤ 2 * n * (N - s - i) := by
    have h1 : N - s - i ≥ 12 * s := by omega
    have h2 : n - s - i ≤ n := by omega
    calc N * (n - s - i) ≤ N * n := Nat.mul_le_mul_left _ h2
      _ = 16 * s * n := by rw [hN]
      _ ≤ 2 * n * (12 * s) := by nlinarith
      _ ≤ 2 * n * (N - s - i) := Nat.mul_le_mul_left _ h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
  have : ((N * (n - s - i) : ℕ) : ℝ) ≤ ((2 * n * (N - s - i) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at this
  linarith

/-- **Weight comparison** between the `n`- and `N = 16 s`-vertex models. -/
theorem weight_ratio_le {n N s a k : ℕ} (hs : 1 ≤ s) (hN : N = 16 * s) (hNn : N ≤ n)
    (ha : a ≤ 3 * s) (hk : k ≤ 3 * s) (hka : k ≤ a) (hn : Even (3 * n)) (hNe : Even (3 * N)) :
    (pairCount (3 * n - 2 * a) : ℝ) / pairCount (3 * n) *
        (((n - s).descFactorial k : ℝ) / (N - s).descFactorial k) ≤
      2 ^ (a + k) * ((N : ℝ) / n) ^ (a - k) *
        ((pairCount (3 * N - 2 * a) : ℝ) / pairCount (3 * N)) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [pairCount_ratio hn (by omega), pairCount_ratio hNe (by omega),
    Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  push_cast [Nat.cast_prod]
  set Pn := ∏ i ∈ range a, ((3 * n - 2 * i - 1 : ℕ) : ℝ)
  set PN := ∏ i ∈ range a, ((3 * N - 2 * i - 1 : ℕ) : ℝ)
  set Dn := ∏ i ∈ range k, ((n - s - i : ℕ) : ℝ)
  set DN := ∏ i ∈ range k, ((N - s - i : ℕ) : ℝ)
  have hPn : 0 < Pn := prod_pos fun i hi => by
    have := mem_range.mp hi; exact_mod_cast (show 0 < 3 * n - 2 * i - 1 by omega)
  have hPN : 0 < PN := prod_pos fun i hi => by
    have := mem_range.mp hi; exact_mod_cast (show 0 < 3 * N - 2 * i - 1 by omega)
  have hDN : 0 < DN := prod_pos fun i hi => by
    have := mem_range.mp hi; exact_mod_cast (show 0 < N - s - i by omega)
  have hP : PN ≤ (2 * N / n) ^ a * Pn := by
    rw [show (2 * N / n : ℝ) ^ a * Pn = ∏ i ∈ range a, (2 * N / n * ((3 * n - 2 * i - 1 : ℕ) : ℝ))
      by rw [prod_mul_distrib, prod_const, card_range]]
    refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i hi => ?_
    have := mem_range.mp hi
    exact pair_factor_le hn0 (by omega) (by omega)
  have hD : Dn ≤ (2 * n / N) ^ k * DN := by
    rw [show (2 * n / N : ℝ) ^ k * DN = ∏ i ∈ range k, (2 * n / N * ((N - s - i : ℕ) : ℝ))
      by rw [prod_mul_distrib, prod_const, card_range]]
    refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i hi => ?_
    have := mem_range.mp hi
    exact ext_factor_le hN hNn (by omega)
  have hpow : (2 * N / n : ℝ) ^ a * (2 * n / N) ^ k = 2 ^ (a + k) * ((N : ℝ) / n) ^ (a - k) := by
    obtain ⟨j, rfl⟩ : ∃ j, a = k + j := ⟨a - k, by omega⟩
    have h4 : (2 * N / n : ℝ) * (2 * n / N) = 2 ^ 2 := by field_simp
    rw [show k + j - k = j by omega, pow_add, mul_right_comm, ← mul_pow, h4, ← pow_mul,
      show (2 : ℝ) ^ (k + j + k) = 2 ^ (2 * k) * 2 ^ j by ring, mul_div_assoc,
      mul_pow, mul_assoc]
  rw [div_mul_div_comm, one_mul, mul_one_div, div_le_div_iff₀ (mul_pos hPn hDN) hPN]
  calc Dn * PN ≤ ((2 * n / N) ^ k * DN) * ((2 * N / n) ^ a * Pn) :=
        mul_le_mul hD hP hPN.le (by positivity)
    _ = 2 ^ (a + k) * ((N : ℝ) / n) ^ (a - k) * (Pn * DN) := by rw [← hpow]; ring

/-- Real powers of a number in `(0, 1]` decrease in the exponent. -/
theorem pow_le_pow_of_le_exp {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {e e' : ℝ} (h : e' ≤ e) :
    x ^ e ≤ x ^ e' :=
  Real.rpow_le_rpow_of_exponent_ge hx0 hx1 h

/-- The exponent bound `a - k ≥ (3s - m)/2` from `3s ≤ 2a - 2k + m`. -/
theorem sub_cast_ge {a k m s : ℕ} (hka : k ≤ a) (h : 3 * s ≤ 2 * a - 2 * k + m) :
    ((3 * s : ℝ) - m) / 2 ≤ ((a - k : ℕ) : ℝ) := by
  have h' : ((3 * s : ℕ) : ℝ) ≤ ((2 * (a - k) + m : ℕ) : ℝ) := by
    exact_mod_cast (show 3 * s ≤ 2 * (a - k) + m by omega)
  push_cast at h'
  rw [Nat.cast_sub hka] at h' ⊢
  linarith

end SharpSingularity
