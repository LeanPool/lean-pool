/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Complement
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Asymptotic -/

@[expose] public section

noncomputable section

namespace FonDerFlaassV2

open scoped Classical in
theorem fdfExactBound2_cubic (N : ℕ) (hN : 2 ≤ N) :
    27 * (fdfExactBound2 N : ℤ) ≤ (N : ℤ) ^ 2 * (5 * (N : ℤ) - 9) := by
  obtain ⟨n, rfl | rfl | rfl⟩ :
      ∃ n : ℕ, N = 3 * n ∨ N = 3 * n + 1 ∨ N = 3 * n + 2 := ⟨N / 3, by omega⟩
  · rw [cast_fdfExactBound2_mul3]
    push_cast
    nlinarith only
  · rw [cast_fdfExactBound2_mul3_add1]
    have hn : (1 : ℤ) ≤ n := by omega
    push_cast
    nlinarith only [hn]
  · rw [cast_fdfExactBound2_mul3_add2]
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    push_cast
    nlinarith only [hn]

open scoped Classical in
theorem complement_polynomial_of_exact_bound (N : ℕ) (G : Fin N → Fin N → Prop)
    (hN : 2 ≤ N) (hb : 2 * (FDF N G).card ≤ fdfExactBound2 N) :
    4 * (N : ℤ) ^ 3 - 18 * (N : ℤ) ^ 2 + 18 * (N : ℤ) ≤
      54 * ((complement N G).card : ℤ) := by
  have hp := fdfExactBound2_cubic N hN
  have hc := six_mul_choose_three_int N
  have hs : ((FDF N G).card : ℤ) + (complement N G).card = (N.choose 3 : ℤ) := by
    exact_mod_cast fdf_add_complement_card N G
  have hb' : 2 * ((FDF N G).card : ℤ) ≤ (fdfExactBound2 N : ℤ) := by
    exact_mod_cast hb
  nlinarith only [hp, hc, hs, hb']

open scoped Classical in
/-- The sharp count gives a uniform density error of at most 2/(3(N-2)). -/
theorem complement_density_of_exact_bound (N : ℕ) (G : Fin N → Fin N → Prop)
    (hN : 3 ≤ N) (hb : 2 * (FDF N G).card ≤ fdfExactBound2 N) :
    (4 : ℝ) / 9 - 2 / (3 * ((N : ℝ) - 2)) ≤
      ((complement N G).card : ℝ) / (N.choose 3 : ℝ) := by
  have hp : 4 * (N : ℝ) ^ 3 - 18 * (N : ℝ) ^ 2 + 18 * (N : ℝ) ≤
      54 * ((complement N G).card : ℝ) := by
    exact_mod_cast complement_polynomial_of_exact_bound N G (by omega) hb
  have hc : 6 * (N.choose 3 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
    exact_mod_cast six_mul_choose_three_int N
  have hNp : 0 < (N : ℝ) - 2 := by
    have h : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [h]
  have hCp : 0 < (N.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hN
  have hd : (2 / (3 * ((N : ℝ) - 2))) * (N.choose 3 : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) / 9 := by
    apply (eq_div_iff (by norm_num : (9 : ℝ) ≠ 0)).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hNp.ne')).mpr
    nlinarith only [hc]
  apply (le_div_iff₀ hCp).mpr
  nlinarith only [hp, hc, hd, Nat.cast_nonneg (α := ℝ) N]

open scoped Classical in
/-- A sufficient order threshold for the complementary density estimate with error `ε`. -/
def asymptoticThreshold (ε : ℝ) : ℕ := 2 + ⌈2 / (3 * ε)⌉₊

open scoped Classical in
theorem complement_asymptotic_of_exact_bound (ε : ℝ) (hε : 0 < ε)
    (N : ℕ) (G : Fin N → Fin N → Prop) (hN : asymptoticThreshold ε ≤ N)
    (hb : 2 * (FDF N G).card ≤ fdfExactBound2 N) :
    (4 : ℝ) / 9 - ε ≤ ((complement N G).card : ℝ) / (N.choose 3 : ℝ) := by
  have hp : 0 < 2 / (3 * ε) := div_pos (by norm_num) (mul_pos (by norm_num) hε)
  have hceil : 0 < ⌈2 / (3 * ε)⌉₊ := Nat.ceil_pos.mpr hp
  have hN' : 2 + ⌈2 / (3 * ε)⌉₊ ≤ N := hN
  have hN3 : 3 ≤ N := by omega
  have hNc : (2 : ℝ) + (⌈2 / (3 * ε)⌉₊ : ℝ) ≤ N := by exact_mod_cast hN'
  have hsmall : 2 / (3 * ε) ≤ (N : ℝ) - 2 := by
    have h := Nat.le_ceil (2 / (3 * ε))
    linarith only [h, hNc]
  have hn2 : 0 < (N : ℝ) - 2 := by
    have h : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    linarith only [h]
  have hx := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hε)).mp hsmall
  have herr : 2 / (3 * ((N : ℝ) - 2)) ≤ ε := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hn2)).mpr
    nlinarith only [hx]
  exact (sub_le_sub_left herr ((4 : ℝ) / 9)).trans
    (complement_density_of_exact_bound N G hN3 hb)

end FonDerFlaassV2
