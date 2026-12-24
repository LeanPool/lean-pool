/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Engine

/-!
# Perron's formula for twisted coefficients

The regular term translates vertically. The conductor parameter grows by
a factor of at most `1 + |u|` under this translation. Integer endpoints allow
exact unsmoothing with a unit forward difference.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist
open ErdosGRH

/-- The archimedean character at a positive integer. -/
def phase (u : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ ((u : ℂ) * I)

theorem norm_phase (u : ℝ) {n : ℕ} (hn : n ≠ 0) : ‖phase u n‖ = 1 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [phase, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp

theorem norm_phase_le (u : ℝ) (n : ℕ) : ‖phase u n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    by_cases h : (u : ℂ) * I = 0
    · simp [phase, h]
    · simp [phase, Complex.zero_cpow h]
  · exact (norm_phase u hn).le

/-- Twist a sequence by the archimedean character. -/
def twist (a : ℕ → ℂ) (u : ℝ) (n : ℕ) : ℂ := a n * phase u n

theorem coeff_twist {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) (u : ℝ) (n : ℕ) :
    ‖twist a u n‖ ≤ Λ n := by
  rw [twist, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_phase_le u n)).trans (ha n)

theorem LSeries_twist (a : ℕ → ℂ) (u : ℝ) (s : ℂ) :
    LSeries (twist a u) s = LSeries a (s - u * I) := by
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      twist, phase, Complex.cpow_sub _ _ hnC, div_div_eq_mul_div]

theorem translated_regular {G : ℂ → ℂ} {M : ℝ} (hG : RegularBound G M) (u : ℝ) :
    RegularBound (fun s => G (s - (u : ℂ) * I)) (M * (1 + |u|)) where
  one_le_M := one_le_mul_of_one_le_of_one_le hG.one_le_M (by simp)
  holomorphic {s} hs := by
    have ht : 1 / 2 < (s - u * I).re := by simpa using hs
    exact (hG.holomorphic ht).comp s (show DifferentiableAt ℂ
      (fun z : ℂ => z - (u : ℂ) * I) s by fun_prop)
  bound {δ σ} hδ hδ₂ hσ hσ₂ t := by
    rw [show (σ : ℂ) + t * I - u * I = σ + ((t - u : ℝ) : ℂ) * I by push_cast; ring]
    refine (hG.bound hδ hδ₂ hσ hσ₂ (t - u)).trans ?_
    have hM : 0 < M := zero_lt_one.trans_le hG.one_le_M
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM.le
    nlinarith [abs_sub t u, abs_nonneg u, mul_nonneg (abs_nonneg t) (abs_nonneg u)]

/-- At an integer endpoint there is no rounding loss from a forward difference. -/
theorem psi1_diff_one (a : ℕ → ℂ) (x : ℕ) :
    psi1 a (x + 1) - psi1 a x = ∑ n ∈ Finset.Icc 1 x, a n := by
  unfold psi1
  rw [← Nat.cast_succ, Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Icc_succ_top (by omega)]
  simp only [ofReal_natCast, ofReal_add, ofReal_one, Nat.cast_succ, sub_self, mul_zero, add_zero]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun n _ => by ring)

end Chowla.PrimeTwist
