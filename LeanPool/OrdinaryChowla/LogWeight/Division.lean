/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LogWeight.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing one prescribed divisor from a sharp interval -/

@[expose] public noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

variable {q d a b : ℕ} {χ : DirichletCharacter ℂ q} {c : ℂ} {C X s : ℝ}

theorem Large.cofactor (h : Large C X) (hd : 0 < d) (hdx : (d : ℝ) ≤ X ^ (1 / 10 : ℝ))
    (hb : X ^ (1 / 2 : ℝ) ≤ (b : ℝ)) :
    Real.log X ≤ 4 * Real.log (b / d : ℕ) := by
  have hx := zero_lt_one.trans_le h.base
  have hdb : d ≤ b := by
    exact_mod_cast hdx.trans ((Real.rpow_le_rpow_of_exponent_le h.base
      (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2)).trans hb)
  have ht : 0 < b / d := Nat.div_pos hdb hd
  have hd' : 0 < (d : ℝ) := by positivity
  have ht' : 0 < ((b / d : ℕ) : ℝ) := by positivity
  have h₁ : (b : ℝ) ≤ 2 * ((b / d : ℕ) : ℝ) * d := by
    have hw : (b : ℝ) < ((b / d : ℕ) : ℝ) * d + d := by exact_mod_cast Nat.lt_div_mul_add hd
    have he : 1 ≤ ((b / d : ℕ) : ℝ) := by exact_mod_cast ht
    linarith only [hw, mul_le_mul_of_nonneg_right he hd'.le]
  have h₂ := (Real.log_le_log (by positivity) (hb.trans h₁))
  have h₃ := Real.log_le_log hd' hdx
  rw [Real.log_rpow hx, Real.log_mul (by positivity) hd'.ne',
    Real.log_mul (by norm_num) ht'.ne'] at h₂
  rw [Real.log_rpow hx] at h₃
  linarith only [h₂, h₃, h.log, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]

theorem sum_multiples (χ : DirichletCharacter ℂ q) (s : ℝ) (hd : 0 < d) (ha : 1 ≤ a) (b : ℕ) :
    (∑ n ∈ Icc a b with d ∣ n, sequence χ s n) =
    sequence χ s d * ∑ m ∈ Icc ((a - 1) / d + 1) (b / d), sequence χ s m := by
  rw [mul_sum]
  refine sum_nbij' (· / d) (d * ·) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨⟨h₁, h₂⟩, _⟩ := (show (a ≤ n ∧ n ≤ b) ∧ d ∣ n from by simpa using hn)
    exact mem_Icc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr
      (by rw [Nat.div_mul_cancel (mem_filter.mp hn).2]; omega), Nat.div_le_div_right h₂⟩
  · intro m hm
    have h₁ : a - 1 < m * d := (Nat.div_lt_iff_lt_mul hd).mp (mem_Icc.mp hm).1
    have h₂ := (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hm).2
    exact mem_filter.mpr ⟨mem_Icc.mpr (by rw [Nat.mul_comm]; omega), dvd_mul_right _ _⟩
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ hd
  · intro n hn
    rw [← sequence_mul, Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem Large.multiples (h : Large C X) (hsave : Saving χ c (C * q ^ 2))
    (hq : (q : ℝ) ≤ (Real.log X) ^ (1 / 100 : ℝ)) (hs : |s| ≤ (Real.log X) ^ (1 / 100 : ℝ))
    (hd : 0 < d) (hdx : (d : ℝ) ≤ X ^ (1 / 10 : ℝ))
    (ha : 1 ≤ a) (hb : X ^ (1 / 2 : ℝ) ≤ (b : ℝ)) :
    ‖∑ n ∈ Icc a b with d ∣ n, sequence χ s n‖ ≤
      (d : ℝ)⁻¹ * ((b : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) := by
  rw [sum_multiples χ s hd ha b, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (sequence_one _ _ hd)).trans ?_
  refine (h.interval hsave hq hs (Nat.succ_pos _) (h.cofactor hd hdx hb)).trans ?_
  have hl := zero_lt_one.trans_le (show 1 ≤ Real.log X by linarith only [h.log])
  exact (div_le_div_of_nonneg_right Nat.cast_div_le
    (by positivity : 0 ≤ (Real.log X) ^ (1 / 2 : ℝ))).trans_eq (by ring)

end Chowla.LogWeight
