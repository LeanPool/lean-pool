/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedArithmetic.Tests
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Powers -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter

lemma tests_pow (W C k : ℕ) (hW : 1 ≤ W) (hC : 2 ≤ C) (hk : 3 ≤ k) :
    ∀ᶠ r : ℝ in atTop, Tests W C (r ^ k) (r ^ k) r := by
  have hC0 : 0 < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : 0 < (16 * (C : ℝ))⁻¹ := by positivity
  have he := tendsto_exp_mul_div_rpow_atTop (k : ℝ) _ hb
  filter_upwards [eventually_ge_atTop (4096 : ℝ), eventually_ge_atTop (C : ℝ),
    eventually_ge_atTop (16 * (W : ℝ)), he.eventually_ge_atTop 2] with r hr hrC hrW hlim
  have hr0 : 1 ≤ r := by linarith
  have hr' : 0 < r := by linarith
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have hk' : r ≤ r ^ k := le_self_pow₀ hr0 (by omega)
  have h₁ : 2 * r ^ k ≤ exp (r / (16 * C)) := by
    change 2 ≤ exp ((16 * (C : ℝ))⁻¹ * r) / r ^ (k : ℝ) at hlim
    rw [rpow_natCast, mul_comm, ← div_eq_mul_inv] at hlim
    exact (le_div_iff₀ (by positivity)).mp hlim
  have h₂ : r ^ k ≤ exp (r / (16 * C)) := by linarith only [h₁, hk', hr']
  refine ⟨by linarith, hC, hW, ?_, by linarith only [h₁, hk', hrC], ?_, by positivity, ?_⟩
  · apply le_trans _ (pow_le_pow_right₀ hr0 hk)
    rw [pow_succ]
    exact (by linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg r)])
  · apply h₂.trans
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hr'.le (by norm_num) (by linarith only [hC'])
  · linarith only [hrW, add_one_le_exp (r / 16)]

lemma Tests.zero_period {W C : ℕ} {p B r : ℝ} (h : Tests W C p B r) : Tests W C p 0 r :=
  { h with period := le_rfl, maxPeriod := (exp_pos _).le }

/-- The detector saving dominates each fixed negative power of R=exp r. -/
lemma exp_saving (r : ℝ) (hr : 100 ≤ r) :
    5 * exp (-(r ^ 3) / 16) ≤ 1 / (exp r) ^ 2 /8 := by
  have h₁ : 40 ≤ exp r := by linarith only [add_one_le_exp r, hr]
  have h₂ : 3 * r ≤ r ^ 3 / 16 := by
    have hpos : 0 < r := by linarith
    have he : 48 ≤ r ^ 2 := by nlinarith only [hr]
    linarith only [mul_le_mul_of_nonneg_right he hpos.le]
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  calc
    _ = 40 * exp (-r ^ 3 / 16 + 2 * r) := by
      rw [exp_add, two_mul, exp_add]
      ring
    _ ≤ exp r * exp (-r ^ 3 / 16 + 2 * r) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ 1 := by rw [← exp_add, exp_le_one_iff]; linarith only [h₂]

end Chowla.MarkedArithmetic
