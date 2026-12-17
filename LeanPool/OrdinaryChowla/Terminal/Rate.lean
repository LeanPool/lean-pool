/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Growth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Losses at the last length -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Terminal
open Ladder

open Real

/-- Growth scale indexed by the exponent `k`. -/
def rate (x : ℝ) (k : ℕ) := exp ((log (R x)) ^ k)

variable {x : ℝ} {k m : ℕ}

@[simp] theorem rate_pos (x : ℝ) (k : ℕ) : 0 < rate x k := exp_pos _

theorem rate_one (hx : 0 < R x) : rate x 1 = R x := by
  rw [rate, pow_one, exp_log hx]

theorem rate_ge_one (hx : 1 ≤ R x) (k : ℕ) : 1 ≤ rate x k :=
  Real.one_le_exp_iff.mpr (pow_nonneg (Real.log_nonneg hx) _)

theorem rate_mono (hx : 1 ≤ log (R x)) (hm : k ≤ m) :
    rate x k ≤ rate x m :=
  exp_le_exp.mpr (pow_le_pow_right₀ hx hm)

theorem tendsto_log_R : Tendsto (fun x : ℝ => log (R x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Ladder.R_tendsto

theorem rate_pow {A : ℝ} (ha : A ≤ log (R x)) (hx : 0 ≤ log (R x)) (k : ℕ) :
    rate x k ^ A ≤ rate x (k + 1) := by
  rw [rate, rate, ← exp_mul, exp_le_exp, pow_succ]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg hx _)

theorem rate_nat_pow {A : ℕ} (ha : (A : ℝ) ≤ log (R x))
    (hx : 0 ≤ log (R x)) (k : ℕ) :
    rate x k ^ A ≤ rate x (k + 1) := by
  rw [← Real.rpow_natCast]
  exact rate_pow ha hx k

theorem rate_max_mul (hx : 2 ≤ log (R x)) (a b : ℕ) :
    rate x a * rate x b ≤ rate x (max a b + 1) := by
  have hx' : 1 ≤ log (R x) := by linarith
  have h₁ := rate_mono hx' (le_max_left a b)
  have h₂ := rate_mono hx' (le_max_right a b)
  refine (mul_le_mul h₁ h₂ (rate_pos ..).le (rate_pos ..).le).trans ?_
  rw [← sq]
  exact rate_nat_pow (by simpa using hx) (by linarith) _

theorem rate_lt_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, rate x k < exp (a * R x) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1)).def
    (show 0 < a / 2 by positivity)
  filter_upwards [R_tendsto.eventually ho, R_tendsto.eventually_ge_atTop 1]
    with x hx hr
  have hp : 0 < R x := by linarith
  have hl := Real.log_nonneg hr
  change ‖log (R x) ^ (k : ℝ)‖ ≤ a / 2 * ‖R x ^ (1 : ℝ)‖ at hx
  rw [Real.rpow_natCast, Real.rpow_one, norm_of_nonneg (by positivity),
    norm_of_nonneg hp.le] at hx
  exact exp_lt_exp.mpr (by linarith [mul_pos ha hp])

theorem rate_atTop (k : ℕ) (hk : 0 < k) :
    Tendsto (fun x => rate x k) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop hk.ne').comp tendsto_log_R)

theorem rate_comp (k m : ℕ) :
    ∀ᶠ x : ℝ in atTop, (log (rate x k) + m) ^ m ≤ log (rate x ((k + 1) * m)) := by
  filter_upwards [tendsto_log_R.eventually_ge_atTop ((m : ℝ) + 1)] with x hx
  simp only [rate, Real.log_exp, pow_mul, pow_succ]
  have hl : 1 ≤ log (R x) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hl' : 0 ≤ log (R x) := by linarith
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith [one_le_pow₀ (n:=k) hl]) _

end Chowla.Terminal
