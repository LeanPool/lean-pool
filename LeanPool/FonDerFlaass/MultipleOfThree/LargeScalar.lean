/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Large Scalar -/

@[expose] public section

namespace Fdf

theorem large_scalar (n r e k Δ Q H3 G : ℤ)
    (hn : r ≤ n) (hr : 40 ≤ r) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hke : 2 * k ≤ e) (her : 4 * e < r ^ 2)
    (hΔ : 3 * r ^ 2 - 4 * e - 2 * (n - r) ^ 2 ≤ 4 * Δ)
    (hH : 4 * H3 ≤ 3 * r ^ 3 - 12 * r * e - 24 * (n - r) * k)
    (hQ : r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * e - 3 * (2 * n + r - 2) * k ≤ 3 * Q)
    (hGQ : Q ≤ G) (hG0 : 0 ≤ G)
    (hJ : Δ ^ 2 ≤ 3 * n * (G + Δ)) : H3 ≤ 3 * G := by
  by_contra! hh
  let d : ℤ := n - r
  have hdn : n = r + d := by dsimp [d]; ring
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hrp : 0 < r := by omega
  have hnp : 0 < n := by omega
  have hex : 39 * r ^ 2 < 100 * (e + 3 * k) := by
    by_contra! hx
    have hx1 := mul_nonneg (le_of_lt hrp) (sub_nonneg.mpr hx)
    have hx2 : 0 ≤ r ^ 2 * (8 * r - 300) := by
      apply mul_nonneg (sq_nonneg _)
      omega
    have hx3 : 0 ≤ 4 * r + 24 * (e + k) := by omega
    nlinarith only [hH, hQ, hGQ, hh, hx1, hx2, hx3, hdn]
  have heu : 0 < 20 * e - 3 * r ^ 2 := by omega
  have hbudget : 4 * r * e + 8 * d * k < r ^ 3 := by
    have hh0 : 0 < H3 := by omega
    change 4 * H3 ≤ 3 * r ^ 3 - 12 * r * e - 24 * d * k at hH
    nlinarith only [hH, hh0]
  have hdmax : 8 * d < 5 * r := by
    by_contra! hx
    have hm := mul_nonneg hk (sub_nonneg.mpr hx)
    have hc : r ^ 2 < 4 * e + 5 * k := by omega
    have hp := mul_pos hrp (sub_pos.mpr hc)
    nlinarith only [hbudget, hm, hp]
  let L : ℤ := 3 * r ^ 2 - 4 * e - 2 * d ^ 2
  change L ≤ 4 * Δ at hΔ
  have hd2 : 64 * d ^ 2 ≤ 25 * r ^ 2 := by
    have h1 := mul_nonneg (show 0 ≤ 5 * r - 8 * d by omega)
      (show 0 ≤ 5 * r + 8 * d by omega)
    nlinarith only [h1]
  have hLlo : 6 * r ^ 2 ≤ 5 * L := by
    dsimp [L]
    nlinarith only [hd2, her]
  have hLhi : 5 * L ≤ 12 * r ^ 2 := by
    dsimp [L]
    nlinarith only [heu, sq_nonneg d]
  have hLlarge : 6 * n ≤ L := by
    have hh2 := mul_nonneg (le_of_lt hrp) (show 0 ≤ r - 40 by omega)
    nlinarith only [hLlo, hh2, hr, hdmax, hdn]
  have hj1 := mul_nonneg (sub_nonneg.mpr hΔ)
    (show 0 ≤ 4 * Δ + L - 12 * n by omega)
  have hj2 : L ^ 2 - 12 * n * L ≤ 48 * n * G := by nlinarith only [hj1, hJ]
  have htop : L ^ 2 - 12 * n * L < 4 * n * (3 * r ^ 3 - 12 * r * e - 24 * d * k) := by
    have hh1 := mul_pos hnp (sub_pos.mpr hh)
    have hh2 := mul_nonneg (le_of_lt hnp)
      (show 0 ≤ 3 * r ^ 3 - 12 * r * e - 24 * d * k - 4 * H3 by
        exact sub_nonneg.mpr hH)
    nlinarith only [hj2, hh1, hh2]
  have hpayL : 300 * n * L ≤ 18 * n * r ^ 3 := by
    have ha := mul_nonneg (le_of_lt hnp) (sub_nonneg.mpr hLhi)
    have hb := mul_nonneg (mul_nonneg (le_of_lt hnp) (sq_nonneg r))
      (show 0 ≤ r - 40 by omega)
    nlinarith only [ha, hb]
  have hpayK : 312 * n * d * r ^ 2 - 800 * n * d * e ≤ 2400 * n * d * k := by
    have h := mul_nonneg (mul_nonneg (le_of_lt hnp) hd)
      (show 0 ≤ 100 * (e + 3 * k) - 39 * r ^ 2 by omega)
    nlinarith only [h]
  have hcontra : 25 * L ^ 2 + 312 * n * d * r ^ 2 - 800 * n * d * e - 318 * n * r ^ 3 + 1200 * n
    * r * e < 0 := by
    nlinarith only [htop, hpayL, hpayK]
  let V : ℤ := 12 * r ^ 2 - 10 * d ^ 2
  have hcoeff : 0 ≤ 20 * n * (3 * r - 2 * d) - (V + 5 * L) := by
    have ha := mul_nonneg (le_of_lt hnp) (show 0 ≤ 5 * r - 8 * d by omega)
    have hb := mul_nonneg (le_of_lt hrp) (sub_nonneg.mpr hn)
    dsimp [V]
    nlinarith only [ha, hb, hLhi, sq_nonneg d, sq_nonneg r]
  have hu := mul_nonneg (le_of_lt heu) hcoeff
  have hbase : 0 ≤ V ^ 2 + 192 * n * d * r ^ 2 - 138 * n * r ^ 3 := by
    rw [hdn]
    have hminor := mul_nonneg (mul_nonneg (sq_nonneg r) hd)
      (show 0 ≤ 54 * r - 48 * d by omega)
    dsimp [V]
    have heq :
        (12 * r ^ 2 - 10 * d ^ 2) ^ 2 + 192 * (r + d) * d * r ^ 2 - 138 * (r + d) * r ^ 3 =
          6 * r ^ 4 + r ^ 2 * d * (54 * r - 48 * d) + 100 * d ^ 4 := by ring
    rw [heq]
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hrp) _)) hminor)
      (mul_nonneg (by norm_num) (pow_nonneg hd _))
  have heq :
      25 * L ^ 2 + 312 * n * d * r ^ 2 - 800 * n * d * e - 318 * n * r ^ 3 + 1200 * n * r * e =
        (V ^ 2 + 192 * n * d * r ^ 2 - 138 * n * r ^ 3) +
          (20 * e - 3 * r ^ 2) * (20 * n * (3 * r - 2 * d) - (V + 5 * L)) := by
    dsimp [L, V]
    ring
  rw [heq] at hcontra
  exact (not_lt_of_ge (add_nonneg hbase hu)) hcontra

end Fdf
