/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform asymptotic bounds for layer-scale errors in the repair estimates. -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

theorem repair_eventually_log_rpow_le (A : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop, Real.log n ^ A ≤ c * n ^ a := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop A ha).def hc,
    eventually_ge_atTop (0 : ℝ)] with n hn hn₀
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn₀ _)] at hn
  exact (le_abs_self _).trans hn

theorem repair_eventually_mul_log_rpow_le {A B C : ℝ} (hAB : A < B) :
    ∀ᶠ n : ℝ in atTop, C * Real.log n ^ A ≤ Real.log n ^ B := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hAB)).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with n hn hlog
  change C ≤ Real.log n ^ (B - A) at hn
  have hpos : 0 < Real.log n := zero_lt_one.trans_le hlog
  calc
    _ ≤ Real.log n ^ (B - A) * Real.log n ^ A :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [← Real.rpow_add hpos, sub_add_cancel]

theorem repair_eventually_stretchedExp_log_le_rpow {c κ D : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, Real.exp (-c * (Real.log n ^ (2 / κ)) ^ κ) ≤ n ^ (-D) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (D / c)),
    eventually_ge_atTop (1 : ℝ)] with n hn hn₁
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn₁
  have hlogD : D ≤ c * Real.log n := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hn) |>.trans_eq
    (mul_comm _ _)
  rw [← Real.rpow_mul hlog, div_mul_cancel₀ _ hκ.ne', Real.rpow_two,
    Real.rpow_def_of_pos (zero_lt_one.trans_le hn₁)]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hlogD hlog]

theorem repair_eventually_pow_nat {p : ℕ} (hp : 0 < p) {f : ℝ → Prop}
    (h : ∀ᶠ n : ℝ in atTop, f n) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → f ((k : ℝ) ^ p) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge N
  refine ⟨k₀, fun k hk => hN _ (hk₀.trans ?_)⟩
  exact_mod_cast hk.trans (Nat.le_self_pow hp.ne' _)

end FPPCurvature
