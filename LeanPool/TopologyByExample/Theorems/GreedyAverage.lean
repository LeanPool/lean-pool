/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Running averages of greedy zero-one sequences

Let `s n` be real targets converging to `t ∈ [0, 1]`, and let `S : ℕ → ℝ` be an accumulator
which, from some index `N` on, grows by one when `S n ≤ s n * n` and is otherwise unchanged.
For positive `n` the condition says that the running average `S n / n` is at most the target
`s n`; so when `S n` counts the ones among the first `n` terms of a zero-one sequence, the
sequence is built greedily from `N` on, after an arbitrary finite prefix. The running average
`S n / n` then converges to `t`, whatever the value of `S N`.

## Main results

* `TopologyByExample.GreedyAverage.exists_le_mul_add`: for every `c > t`, eventually
  `S n ≤ c * n + C` for some constant `C`.
* `TopologyByExample.GreedyAverage.exists_mul_sub_le`: for every `c < t`, eventually
  `c * n - C ≤ S n` for some constant `C`.
* `TopologyByExample.GreedyAverage.tendsto_div`: the running average `S n / n` converges to `t`.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Filter Topology
namespace TopologyByExample.GreedyAverage

variable {s S : ℕ → ℝ} {t : ℝ} {N : ℕ}

/-- Let `s n → t` with `0 ≤ t`, and let `S` grow by one from `N` on exactly when
`S n ≤ s n * n`, and otherwise stay unchanged. Then for every `c > t` there is a constant `C`
with `S n ≤ c * n + C` for all large `n`. -/
theorem exists_le_mul_add (hs : Tendsto s atTop (𝓝 t)) (ht0 : 0 ≤ t)
    (hS : ∀ n ≥ N, S (n + 1) = if S n ≤ s n * n then S n + 1 else S n) {c : ℝ} (hc : t < c) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, S n ≤ c * n + C := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hs.eventually (eventually_lt_nhds hc))
  set K := max N K₀
  refine ⟨max 1 (S K - c * K), eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩⟩
  have hC := le_max_left (1 : ℝ) (S K - c * K)
  induction n, hn using Nat.le_induction with
  | base => linarith [le_max_right (1 : ℝ) (S K - c * K)]
  | succ n hn ih =>
    have hsn := hK₀ n ((le_max_right _ _).trans hn)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have he : c * ((n : ℝ) + 1) = c * n + c := by ring
    rw [hS n ((le_max_left _ _).trans hn)]
    push_cast
    split_ifs with h
    · have : s n * n ≤ c * n := mul_le_mul_of_nonneg_right hsn.le hn0
      linarith
    · linarith

/-- Let `s n → t` with `t ≤ 1`, and let `S` grow by one from `N` on exactly when
`S n ≤ s n * n`, and otherwise stay unchanged. Then for every `c < t` there is a constant `C`
with `c * n - C ≤ S n` for all large `n`. -/
theorem exists_mul_sub_le (hs : Tendsto s atTop (𝓝 t)) (ht1 : t ≤ 1)
    (hS : ∀ n ≥ N, S (n + 1) = if S n ≤ s n * n then S n + 1 else S n) {c : ℝ} (hc : c < t) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, c * n - C ≤ S n := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hs.eventually (eventually_gt_nhds hc))
  set K := max N K₀
  refine ⟨max 1 (c * K - S K), eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩⟩
  have hC := le_max_left (1 : ℝ) (c * K - S K)
  induction n, hn using Nat.le_induction with
  | base => linarith [le_max_right (1 : ℝ) (c * K - S K)]
  | succ n hn ih =>
    have hsn := hK₀ n ((le_max_right _ _).trans hn)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have he : c * ((n : ℝ) + 1) = c * n + c := by ring
    rw [hS n ((le_max_left _ _).trans hn)]
    push_cast
    split_ifs with h
    · linarith
    · have : c * n ≤ s n * n := mul_le_mul_of_nonneg_right hsn.le hn0
      linarith

/-- **Running averages of greedy zero-one sequences.** Let `s n → t` with `0 ≤ t ≤ 1`, and let
`S : ℕ → ℝ` grow by one from `N` on exactly when `S n ≤ s n * n` (for positive `n`: when the
running average `S n / n` is at most the target `s n`), and otherwise stay unchanged. Then the
running average `S n / n` converges to `t`. -/
theorem tendsto_div (hs : Tendsto s atTop (𝓝 t)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hS : ∀ n ≥ N, S (n + 1) = if S n ≤ s n * n then S n + 1 else S n) :
    Tendsto (fun n : ℕ ↦ S n / n) atTop (𝓝 t) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨C, hC⟩ := exists_mul_sub_le hs ht1 hS (show (a + t) / 2 < t by linarith)
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat C).eventually
      (eventually_lt_nhds (show (0 : ℝ) < (a + t) / 2 - a by linarith))
    filter_upwards [hC, hsmall, eventually_gt_atTop 0] with n hn hCn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_lt_iff₀ hn'] at hCn
    rw [lt_div_iff₀ hn']
    have := sub_mul ((a + t) / 2) a (n : ℝ)
    linarith
  · obtain ⟨C, hC⟩ := exists_le_mul_add hs ht0 hS (show t < (t + b) / 2 by linarith)
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat C).eventually
      (eventually_lt_nhds (show (0 : ℝ) < b - (t + b) / 2 by linarith))
    filter_upwards [hC, hsmall, eventually_gt_atTop 0] with n hn hCn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_lt_iff₀ hn'] at hCn
    rw [div_lt_iff₀ hn']
    have := sub_mul b ((t + b) / 2) (n : ℝ)
    linarith

end TopologyByExample.GreedyAverage
