/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.MutualInfo.Info
public import LeanPool.PlanarHalvingLines.MutualInfo.Numeric

/-! # Closeness of points sharing a weighted cell -/

@[expose] public section

namespace Halving.MutualInfo

open Finset Real

section Pairing

theorem pair_close {A x x' y y' s s' si sn xj : ℝ} {i j n : ℕ} (hA : 0 ≤ A) (hin : i ≤ n)
    (hx : xj ≤ x ∧ x ≤ xj + 1 / 2 ^ j) (hx' : xj ≤ x' ∧ x' ≤ xj + 1 / 2 ^ j)
    (hs : si ≤ s ∧ s ≤ si + 1 / 2 ^ i) (hs' : si ≤ s' ∧ s' ≤ si + 1 / 2 ^ i)
    (hsn : si ≤ sn ∧ sn ≤ si + 1 / 2 ^ i)
    (hy : |(y - sn * x) - (y' - sn * x')| ≤ A * (1 / 2 ^ j) * (1 / 2 ^ n)) :
    |2 ^ i * 2 ^ j * (y - si * x) - 2 ^ i * 2 ^ j * (y' - si * x')| ≤ A + 3 ∧
    |2 ^ i * 2 ^ j * (y - s * (x - xj) - si * xj) - 2 ^ i * 2 ^ j * (y' - s' * (x' - xj) - si * xj)|
      ≤ A + 3 := by
  have hi : (0:ℝ) < 2 ^ i := by positivity
  have hj : (0:ℝ) < 2 ^ j := by positivity
  have hn : (2:ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hin
  set a : ℝ := 2 ^ i * 2 ^ j with ha
  have ha0 : 0 < a := by positivity
  have hz : |a * (y - si * x) - a * (y' - si * x')| ≤ A + 1 := by
    have e : a * (y - si * x) - a * (y' - si * x') =
        a * ((y - sn * x) - (y' - sn * x')) + a * ((sn - si) * (x - x')) := by ring
    rw [e]
    have t1 : |a * ((y - sn * x) - (y' - sn * x'))| ≤ A := by
      rw [abs_mul, abs_of_pos ha0]
      calc a * |(y - sn * x) - (y' - sn * x')| ≤ a * (A * (1 / 2 ^ j) * (1 / 2 ^ n)) :=
            mul_le_mul_of_nonneg_left hy ha0.le
        _ = A * (2 ^ i / 2 ^ n) := by rw [ha]; field_simp
        _ ≤ A * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hn) hA
        _ = A := mul_one A
    have t2 : |a * ((sn - si) * (x - x'))| ≤ 1 := by
      rw [abs_mul, abs_of_pos ha0, abs_mul]
      have h1 : |sn - si| ≤ 1 / 2 ^ i := by rw [abs_le]; constructor <;> linarith
      have h2 : |x - x'| ≤ 1 / 2 ^ j := by rw [abs_le]; constructor <;> linarith
      calc a * (|sn - si| * |x - x'|) ≤ a * (1 / 2 ^ i * (1 / 2 ^ j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) ha0.le
        _ = 1 := by rw [ha]; field_simp
    calc _ ≤ |a * ((y - sn * x) - (y' - sn * x'))| + |a * ((sn - si) * (x - x'))| :=
          abs_add_le _ _
      _ ≤ A + 1 := add_le_add t1 t2
  refine ⟨by linarith, ?_⟩
  have e : a * (y - s * (x - xj) - si * xj) - a * (y' - s' * (x' - xj) - si * xj) =
      (a * (y - si * x) - a * (y' - si * x')) - a * ((s - si) * (x - xj)) +
        a * ((s' - si) * (x' - xj)) := by ring
  rw [e]
  have b1 : ∀ t u : ℝ, si ≤ t → t ≤ si + 1 / 2 ^ i → xj ≤ u → u ≤ xj + 1 / 2 ^ j →
      |a * ((t - si) * (u - xj))| ≤ 1 := by
    intro t u ht1 ht2 hu1 hu2
    rw [abs_of_nonneg (mul_nonneg ha0.le (mul_nonneg (by linarith) (by linarith)))]
    calc a * ((t - si) * (u - xj)) ≤ a * (1 / 2 ^ i * (1 / 2 ^ j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (by linarith)
            (by positivity)) ha0.le
      _ = 1 := by rw [ha]; field_simp
  have k1 := b1 s x hs.1 hs.2 hx.1 hx.2
  have k2 := b1 s' x' hs'.1 hs'.2 hx'.1 hx'.2
  calc _ ≤ |a * (y - si * x) - a * (y' - si * x') - a * ((s - si) * (x - xj))| +
        |a * ((s' - si) * (x' - xj))| := abs_add_le _ _
    _ ≤ (|a * (y - si * x) - a * (y' - si * x')| + |a * ((s - si) * (x - xj))|) +
        |a * ((s' - si) * (x' - xj))| := by
        gcongr; exact abs_sub _ _
    _ ≤ A + 3 := by linarith

end Pairing

end Halving.MutualInfo
