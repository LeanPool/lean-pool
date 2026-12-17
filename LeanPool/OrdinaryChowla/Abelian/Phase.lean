/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Abelian.Test
public import LeanPool.OrdinaryChowla.Abelian.Parts
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Periodic and smooth factors of real polynomial phases -/

@[expose] public section
noncomputable section
open Finset Polynomial OAI.Erdos3

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)

theorem phase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  rw [ePhase, AddCircle.coe_add, CircleFourier.character_add]
  rfl

theorem phase_int (n : ℤ) : ePhase (n : ℝ) = 1 := by
  have he : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr
    ⟨n, by simp [zsmul_eq_mul]⟩
  rw [ePhase, he]
  simp

theorem phase_lip (x y : ℝ) : ‖ePhase x - ePhase y‖ ≤ 8 * |x - y| := by
  have h := CircleFourier.character_lipschitz.dist_le_mul (x : UnitAddCircle) (y : UnitAddCircle)
  rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq,
    CircleFourier.coe_characterLipConstant] at h
  refine h.trans (mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num))
  · linarith [Real.pi_lt_four]
  · simpa using round_le (x - y) 0

/-- An integer polynomial divided by b gives a phase of period b. -/
theorem periodic_rational (R : ℤ[X]) {b : ℕ} (hb : 0 < b) :
    Function.Periodic
      (fun n : ℕ => ePhase ((R.map (Int.castRingHom ℝ)).eval (n : ℝ) / b)) b := by
  intro n
  have hd : (b : ℤ) ∣ R.eval ((n : ℤ) + b) - R.eval (n : ℤ) := by
    simpa only [add_sub_cancel_left] using sub_dvd_eval_sub ((n : ℤ) + b) (n : ℤ) R
  obtain ⟨a, ha⟩ := hd
  have he (m : ℕ) : (R.map (Int.castRingHom ℝ)).eval (m : ℝ) = ((R.eval (m : ℤ) : ℤ) : ℝ) := by
    simp
  have he' : ((R.eval ((n + b : ℕ) : ℤ) : ℤ) : ℝ) / b = ((R.eval (n : ℤ) : ℤ) : ℝ) / b + a := by
    have h' := congrArg (fun i : ℤ => (i : ℝ)) ha
    push_cast at h' ⊢
    have hp : (b : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  simp only [he, he', phase_add, phase_int, mul_one]

theorem periodic_monomial (a : ℤ) (k : ℕ) {b : ℕ} (hb : 0 < b) :
    Function.Periodic (fun n : ℕ => ePhase (a / (b : ℝ) * (n : ℝ) ^ k)) b := by
  have h := periodic_rational (C a * X ^ k) hb
  simpa only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, eval_mul, eval_C,
    eval_pow, eval_X, Int.coe_castRingHom, div_mul_eq_mul_div] using h

theorem variation_monomial (γ : ℝ) (k N : ℕ) :
    ∑ i ∈ range N, ‖ePhase (γ * ((i + 1 : ℕ) : ℝ) ^ k) - ePhase (γ * (i : ℝ) ^ k)‖ ≤
      8 * |γ| * (N : ℝ) ^ k := by
  calc
    _ ≤ ∑ i ∈ range N, 8 * |γ| * (((i + 1 : ℕ) : ℝ) ^ k - (i : ℝ) ^ k) := by
      refine sum_le_sum fun i _ => (phase_lip _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ (Nat.cast_nonneg i) (Nat.cast_le.mpr (Nat.le_succ i)) k)),
        mul_assoc]
    _ = 8 * |γ| * ((N : ℝ) ^ k - ((0 : ℕ) : ℝ) ^ k) := by
      rw [← mul_sum, sum_range_sub (fun i => (i : ℝ) ^ k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem log_phase (T : ℝ) {n : ℕ} (hn : 0 < n) :
    ePhase (T * Real.log n) = (n : ℂ) ^ (((2 * Real.pi * T : ℝ) : ℂ) * Complex.I) := by
  have h₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ePhase, CircleFourier.character_coe_exp, Complex.cpow_def_of_ne_zero h₀]
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    simp
  rw [hlog]
  congr 1
  push_cast
  ring

end Chowla.Abelian
