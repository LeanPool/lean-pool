/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Target
public import LeanPool.OrdinaryChowla.Mellin.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common observation scale and the height of the finite grid -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {X C Q U H Y K : ℝ} {j g m : ℕ}

theorem saving_ge (hL : 1 ≤ Real.log X) : 1 ≤ saving X :=
  Real.one_le_rpow hL (by norm_num)

theorem saving_sq (hL : 1 ≤ Real.log X) :
    (saving X) ^ 2 ≤ Real.log X ^ ((1 : ℝ) / 100) := by
  rw [saving, ← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X)]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem saving_prime (hL : 1 ≤ Real.log X) (hQ : Real.log X ^ 44 ≤ Q) :
    (saving X) ^ 7 ≤ Q := by
  refine le_trans ?_ hQ
  rw [saving, ← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X),
    ← Real.rpow_natCast (Real.log X) 44]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem saving_low (hL : 1 ≤ Real.log X) :
    saving X ≤ Real.log X ^ ((1 : ℝ) / 2) :=
  Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem budget_lower (hH : 1 ≤ H)
    (h : 3 * (H * (2 + 2 * ((j : ℝ) + 1))) ^ (j + 1) ≤ U) :
    H ≤ U ∧ 3 * (H * (2 + 2 * (j : ℝ))) ^ j ≤ U := by
  let a := H * (2 + 2 * ((j : ℝ) + 1))
  have h₁ : H ≤ a := by
    unfold a
    exact le_mul_of_one_le_right (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h₂ := hH.trans h₁
  have hp : 0 ≤ a ^ (j + 1) := pow_nonneg (zero_le_one.trans h₂) _
  have hh : 0 ≤ H := zero_le_one.trans hH
  constructor
  · refine h₁.trans ?_
    have hle : a ≤ a ^ (j + 1) := by
      simpa using pow_le_pow_right₀ h₂ (show 1 ≤ j + 1 by omega)
    exact hle.trans ((le_mul_of_one_le_left hp (by norm_num : (1 : ℝ) ≤ 3)).trans h)
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith : 2 + 2 * (j : ℝ) ≤ 2 + 2 * ((j : ℝ) + 1)) hh) j).trans
    (pow_le_pow_right₀ h₂ (by omega))

theorem cofactor_scale (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hQ' : Q ≤ X ^ ((1 : ℝ) / 10))
    (hg : 1 ≤ g) (hg' : (g : ℝ) ≤ Q) :
    X ^ ((1 : ℝ) / 2) ≤ X / g / Q ∧ X / g / Q ≤ X := by
  have hx := zero_lt_one.trans_le hX
  have hq := zero_lt_one.trans_le hQ
  have hg₀ : 0 < g := hg
  constructor
  · rw [le_div_iff₀ hq, le_div_iff₀ (by positivity)]
    calc
      _ ≤ X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 10) * X ^ ((1 : ℝ) / 10) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQ' (by positivity)) (hg'.trans hQ')
          (by positivity) (by positivity)
      _ ≤ X := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        exact Real.rpow_le_self_of_one_le hX (by norm_num)
  exact (div_le_self (by positivity) hQ).trans
    (div_le_self hx.le (by exact_mod_cast hg))

theorem grid_height {τ : ℝ} (hX : 2 ≤ X) (hC : 0 ≤ C) (hτ : |τ| ≤ X ^ C)
    (hY : Y ≤ X) (hm : (m : ℝ) ≤ 2 * Y) {z : ℕ × ℕ} (hz : z ∈ grid m) :
    |τ + time z| ≤ X ^ (C + 3) := by
  have hx : 0 < X := by linarith
  obtain ⟨hz₁, hz₂⟩ := mem_product.mp hz
  have h₁ : (z.1 : ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hz₁)
  have h₂ : (z.2 : ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hz₂)
  have hs : |time z| ≤ 2 * X := by
    rw [time, abs_le]
    have h₃ := Nat.cast_nonneg (α := ℝ) z.1
    have h₄ := Nat.cast_nonneg (α := ℝ) z.2
    constructor <;> linarith
  have hc := Real.one_le_rpow (by linarith : 1 ≤ X) hC
  calc
    _ ≤ X ^ C + 2 * X := (abs_add_le _ _).trans (add_le_add hτ hs)
    _ ≤ X ^ C * X ^ 3 := by
      have h₅ : 1 + 2 * X ≤ X ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ X ^ 2 by nlinarith) hx.le]
      have h₆ : 2 * X ≤ X ^ C * (2 * X) := le_mul_of_one_le_left (by positivity) hc
      linarith only [h₆, mul_le_mul_of_nonneg_left h₅ (zero_le_one.trans hc)]
    _ = X ^ (C + 3) := by rw [Real.rpow_add hx, Real.rpow_ofNat]

end Chowla.Mellin
