/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Growth
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An absolute lower bound for `entireL χ` on `re s = 2`

`|L(s, χ)| ≥ 1 - ∑_{n ≥ 2} n^{-2} = 2 - π²/6 > 1/3` for `re s ≥ 2`, and `|s - 1| ≥ 1` on
`re s = 2`. No Euler product or Möbius inversion needed. These points are the centres of the
Borel–Carathéodory discs in `LogDeriv.lean`.
-/

@[expose] public noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt

open GRH (entireL)

namespace ErdosGRH

/-- Term `n = 1` is `1`; the rest is at most `π²/6 - 1 < 2/3` (since `π < 3.15`). -/
theorem norm_LSeries_char_ge {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 2 ≤ s.re) :
    1 / 3 ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
  have hsum : LSeriesSummable (fun n : ℕ ↦ χ n) s :=
    χ.LSeriesSummable_of_one_lt_re (by linarith)
  have h1 : Summable (fun n ↦ LSeries.term (fun n : ℕ ↦ χ n) s (n + 1)) :=
    (summable_nat_add_iff 1).2 hsum
  set rest := ∑' n : ℕ, LSeries.term (fun n : ℕ ↦ χ n) s (n + 1 + 1) with hrest_def
  have hsplit : LSeries (fun n : ℕ ↦ χ n) s = 1 + rest := by
    rw [LSeries, hsum.tsum_eq_zero_add, h1.tsum_eq_zero_add, hrest_def]
    simp
  have hg : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
    simpa [Finset.sum_range_succ] using this
  have hterm : ∀ n : ℕ,
      ‖LSeries.term (fun n : ℕ ↦ χ n) s (n + 1 + 1)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq, ite_eq_right (by omega)]
    have hn1 : (1 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hpow : ((n + 1 + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hn1 hs
    have hpos : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
    calc ‖χ ↑(n + 1 + 1)‖ / ((n + 1 + 1 : ℕ) : ℝ) ^ s.re
        ≤ 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ (2 : ℝ) :=
          div_le_div₀ zero_le_one (χ.norm_le_one _) hpos hpow
      _ = 1 / ((n : ℝ) + 2) ^ 2 := by
          rw [Real.rpow_two]
          push_cast
          ring
  have hrest : ‖rest‖ ≤ Real.pi ^ 2 / 6 - 1 := tsum_of_norm_bounded hg hterm
  have key : (1 : ℝ) ≤ ‖1 + rest‖ + ‖rest‖ := by
    have := norm_add_le (1 + rest) (-rest)
    simpa using this
  have hpi : Real.pi ^ 2 < 10 := by
    have h := Real.pi_lt_d2
    have h0 := Real.pi_pos
    norm_num at h
    nlinarith
  rw [hsplit]
  linarith

/-- The `lower` field of `BridgeInput`. -/
theorem quarter_le_norm_entireL_two {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) :
    1 / 4 ≤ ‖entireL χ (2 + t * I)‖ := by
  set s : ℂ := 2 + t * I with hs_def
  have hre : s.re = 2 := by simp [s]
  have hs1 : 1 < s.re := by rw [hre]; norm_num
  have hL := norm_LSeries_char_ge χ (s := s) (by rw [hre])
  rw [entireL]
  split_ifs with hχ
  · subst hχ
    have hne : s ≠ 1 := by
      intro h
      rw [h] at hre
      norm_num at hre
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries _ hs1,
      norm_mul]
    have h1 : 1 ≤ ‖s - 1‖ := by
      have hre1 : (s - 1).re = 1 := by rw [sub_re, hre]; norm_num
      calc (1 : ℝ) = |(s - 1).re| := by rw [hre1]; norm_num
        _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    nlinarith [norm_nonneg (LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ N) n) s)]
  · rw [DirichletCharacter.LFunction_eq_LSeries _ hs1]
    linarith

end ErdosGRH
