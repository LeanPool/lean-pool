/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.SmallScalar
public import LeanPool.FonDerFlaass.MultipleOfThree.LargeScalar

/-! # Small Bridge -/

@[expose] public section

namespace Fdf

theorem allScalar (n r α β a b m e DA DB Pa2 Pb2 H3 Q Δ G : ℤ)
    (hn : r ≤ n) (hr : 2 ≤ r) (hα : 0 < α) (hβ : 0 < β)
    (hrab : α + β = r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (he : a + b + m = e) (he' : e < α * β)
    (hDA : DA = β + (α * β - e) / (r - 1)) (hDB : DB = α + (α * β - e) / (r - 1))
    (hPa : DA * Pa2 ≤ 2 * (DA ^ 2 * a + a ^ 2)) (hPb : DB * Pb2 ≤ 2 * (DB ^ 2 * b + b ^ 2))
    (hH0 : H3 + 6 * (n - r) * min a b ≤ 3 * (r * α * β - r * e - 2 * r * m))
    (hH1 : 2 * (H3 + 6 * (n - r) * min a b) ≤ 6 * (r * α * β - 2 * r * e - 2 * r * m + 2 * (DA
      + DB) * m) + 3 * (Pa2 + Pb2))
    (hQ0 : 0 ≤ Q)
    (hQ1 : 3 * Q ≥ r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * e - 3 * (2 * n + r - 2) * min a b)
    (hQA : 6 * Q ≥ 2 * r * (r - 1) * (2 * r - 1) - 12 * (r - 1) * e - 6 * (n + β - 2) * a - 3 * Pa2)
    (hQB : 6 * Q ≥ 2 * r * (r - 1) * (2 * r - 1) - 12 * (r - 1) * e - 6 * (n + α - 2) * b - 3 * Pb2)
    (hΔ : 3 * r ^ 2 - 4 * e - 2 * (n - r) ^ 2 ≤ 4 * Δ) (hGQ : Q ≤ G)
    (hG0 : 0 ≤ G) (hJ : Δ ^ 2 ≤ 3 * n * (G + Δ)) : H3 ≤ 3 * G := by
  by_cases hR : 40 ≤ r
  · have hgap : 0 ≤ r ^ 2 - 4 * α * β := by
      rw [← hrab]
      nlinarith only [sq_nonneg (α - β)]
    have hmul := mul_nonneg (show 0 ≤ r by omega) hgap
    have hmissing := mul_nonneg (show 0 ≤ r by omega) hm
    have hk : 2 * min a b ≤ e := by
      have h1 := min_le_left a b
      have h2 := min_le_right a b
      omega
    apply large_scalar n r e (min a b) Δ Q H3 G hn hR (by omega) (le_min ha hb)
      hk (by nlinarith only [hgap, he']) hΔ _ hQ1 hGQ hG0 hJ
    nlinarith only [hmul, hmissing, hH0]
  · have hbase : 3 * smallBase r ≤ r * (r - 1) * (2 * r - 1) := by
      have h := Int.ediv_mul_le (r * (r - 1) * (2 * r - 1)) (by decide : (3 : ℤ) ≠ 0)
      unfold smallBase
      nlinarith only [h]
    have hshift : 0 ≤ (n - r) * min a b := mul_nonneg (by omega) (le_min ha hb)
    have hq0 : 0 ≤ Q + 2 * (n - r) * min a b := by nlinarith only [hQ0, hshift]
    have hq1 : smallBase r - 2 * (r - 1) * e - (3 * r - 2) * min a b ≤ Q + 2 * (n - r)
      * min a b := by
      nlinarith only [hQ1, hbase]
    have hqa : a ≤ b → 2 * (Q + 2 * (n - r) * min a b)≥
          2 * (smallBase r - 2 * (r - 1) * e - (r + β - 2) * a) - Pa2 := by
      intro hab
      rw [min_eq_left hab]
      have hd := mul_nonneg (show 0 ≤ n - r by omega) ha
      nlinarith only [hQA, hbase, hd]
    have hqb : b ≤ a → 2 * (Q + 2 * (n - r) * min a b)≥
          2 * (smallBase r - 2 * (r - 1) * e - (r + α - 2) * b) - Pb2 := by
      intro hba
      rw [min_eq_right hba]
      have hd := mul_nonneg (show 0 ≤ n - r by omega) hb
      nlinarith only [hQB, hbase, hd]
    have h := smallScalar r α β a b m e DA DB Pa2 Pb2
      (H3 + 6 * (n - r) * min a b) (Q + 2 * (n - r) * min a b) hr (by omega)
      hα hβ hrab ha hb hm he he' hDA hDB hPa hPb hH0 hH1 hq0 hq1 hqa hqb
    nlinarith only [h, hGQ]

end Fdf
