/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Interface

/-!
# Sensitivity and interval bounds

A prediction is only falsifiable if its error bars are proved.
This file gives exact difference formulas and Lipschitz-style
bounds for the bounce coefficient as a function of impedance
ratio, so a measured ratio interval maps to a proved bounce
interval, and a measured bounce interval maps back to a proved
ratio interval through the inversion.

All bounds are exact rational inequalities. No floating point,
no fitting.
-/

namespace LeanPool.BounceInterface

public section

/-- Exact difference of bounce amplitudes at two impedance ratios.
    The numerator is twice the ratio difference; the denominator
    is the product of the two `(ratio + 1)` factors. -/
theorem rFromZRatio_sub (a b : Rat) (ha : a + 1 ≠ 0) (hb : b + 1 ≠ 0) :
    rFromZRatio b - rFromZRatio a
      = 2 * (b - a) / ((a + 1) * (b + 1)) := by
  unfold rFromZRatio; grind

/-- Sensitivity bound: on ratios at least `m > 0`, changing the
    ratio by `d` changes the bounce by at most `2|d|/(m+1)^2`,
    stated here without absolute values as a two-sided bound. -/
theorem rFromZRatio_lipschitz (a b m : Rat)
    (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    - (2 * (b - a) / (m + 1) ^ 2) ≤ rFromZRatio b - rFromZRatio a
      ∧ rFromZRatio b - rFromZRatio a ≤ 2 * (b - a) / (m + 1) ^ 2
      ∨ - (2 * (a - b) / (m + 1) ^ 2) ≤ rFromZRatio b - rFromZRatio a
      ∧ rFromZRatio b - rFromZRatio a ≤ 2 * (a - b) / (m + 1) ^ 2 := by
  by_cases hab : a ≤ b
  · left
    have hdiff := rFromZRatio_sub a b (by grind) (by grind)
    have hden_pos : (0 : Rat) < (a + 1) * (b + 1) :=
      Rat.mul_pos (by grind) (by grind)
    have hden_ge : (m + 1) ^ 2 ≤ (a + 1) * (b + 1) := by
      have h1 : (m + 1) * (m + 1) ≤ (a + 1) * (m + 1) :=
        Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
      have h2 : (a + 1) * (m + 1) ≤ (a + 1) * (b + 1) :=
        Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
      have he : (m + 1) ^ 2 = (m + 1) * (m + 1) := by grind
      rw [he]; grind
    have hnum : (0 : Rat) ≤ 2 * (b - a) := by grind
    have hle : 2 * (b - a) / ((a + 1) * (b + 1))
        ≤ 2 * (b - a) / (m + 1) ^ 2 :=
      div_le_div_of_den_le _ _ _ hnum (by
        have he : (m + 1) ^ 2 = (m + 1) * (m + 1) := by grind
        rw [he]; exact Rat.mul_pos (by grind) (by grind)) hden_ge
    have hnonneg : (0 : Rat) ≤ rFromZRatio b - rFromZRatio a := by
      rw [hdiff]
      exact div_nonneg_of_nonneg _ _ hnum hden_pos
    constructor <;> grind
  · right
    have hba : b ≤ a := by grind
    have hdiff := rFromZRatio_sub a b (by grind) (by grind)
    have hden_pos : (0 : Rat) < (a + 1) * (b + 1) :=
      Rat.mul_pos (by grind) (by grind)
    have hden_ge : (m + 1) ^ 2 ≤ (a + 1) * (b + 1) := by
      have h1 : (m + 1) * (m + 1) ≤ (a + 1) * (m + 1) :=
        Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
      have h2 : (a + 1) * (m + 1) ≤ (a + 1) * (b + 1) :=
        Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
      have he : (m + 1) ^ 2 = (m + 1) * (m + 1) := by grind
      rw [he]; grind
    have hnum : (0 : Rat) ≤ 2 * (a - b) := by grind
    have hle : 2 * (a - b) / ((a + 1) * (b + 1))
        ≤ 2 * (a - b) / (m + 1) ^ 2 :=
      div_le_div_of_den_le _ _ _ hnum (by
        have he : (m + 1) ^ 2 = (m + 1) * (m + 1) := by grind
        rw [he]; exact Rat.mul_pos (by grind) (by grind)) hden_ge
    have hnonpos : rFromZRatio b - rFromZRatio a ≤ 0 := by
      rw [hdiff]
      apply div_le_zero_of_nonpos _ _ _ hden_pos
      grind
    have hge : - (2 * (a - b) / (m + 1) ^ 2)
        ≤ rFromZRatio b - rFromZRatio a := by
      rw [hdiff]
      have he : 2 * (b - a) / ((a + 1) * (b + 1))
          = - (2 * (a - b) / ((a + 1) * (b + 1))) := by grind
      rw [he]; grind
    constructor <;> grind

/-- Interval propagation, forward: a ratio known to lie in
    `(lo, hi)` gives a bounce strictly inside the endpoint bounces.
    This is the proved error bar behind every table row. -/
theorem r_mem_of_ratio_mem (z lo hi : Rat)
    (hlo : 0 < lo) (h1 : lo < z) (h2 : z < hi) :
    rFromZRatio lo < rFromZRatio z ∧ rFromZRatio z < rFromZRatio hi :=
  ⟨rFromZRatio_mono lo z hlo h1,
   rFromZRatio_mono z hi (by grind) h2⟩

/-- Interval width shrinks: the bounce interval is narrower than
    twice the ratio interval, for ratios above 1. Predictions get
    sharper, not vaguer, at high contrast. -/
theorem r_interval_width_lt (lo hi : Rat)
    (hlo : 1 < lo) (hhi : lo < hi) :
    rFromZRatio hi - rFromZRatio lo < (hi - lo) / 2 := by
  have hdiff := rFromZRatio_sub lo hi (by grind) (by grind)
  rw [hdiff, Rat.div_lt_iff (Rat.mul_pos (by grind) (by grind))]
  have h1 : (4 : Rat) < (lo + 1) * (hi + 1) := by
    have ha : (2 : Rat) < lo + 1 := by grind
    have hb : (2 : Rat) < hi + 1 := by grind
    have hstep : (2 : Rat) * (hi + 1) < (lo + 1) * (hi + 1) :=
      Rat.mul_lt_mul_of_pos_right ha (by grind)
    grind
  have hpos : (0 : Rat) < hi - lo := by grind
  have := Rat.mul_lt_mul_of_pos_right h1 hpos
  grind

/-- Inversion is monotone on (-1, 1): a bigger measured bounce
    always means a bigger impedance ratio. No ambiguity in reading
    a measurement backwards. -/
@[expose] def zFromR (r : Rat) : Rat := (1 + r) / (1 - r)

theorem zFromR_mono (a b : Rat) (_ha : -1 < a) (hb : b < 1) (hab : a < b) :
    zFromR a < zFromR b := by
  unfold zFromR
  apply div_lt_div_of_cross _ _ _ _ (by grind) (by grind)
  grind

/-- Inversion round trip, both directions. -/
theorem zFromR_rFromZRatio (z : Rat) (hz : z + 1 ≠ 0) (hz2 : z ≠ 0) :
    zFromR (rFromZRatio z) = z := by
  unfold zFromR; exact inversion z hz hz2

theorem rFromZRatio_zFromR (r : Rat) (hr : r ≠ 1) (_hr2 : 1 + r ≠ 0) :
    rFromZRatio (zFromR r) = r := by
  unfold rFromZRatio zFromR; grind

/-- Interval propagation, backward: a bounce measured inside
    `(lo, hi)` forces the impedance ratio inside the inverted
    endpoint interval. Falsifiability in both directions. -/
theorem ratio_mem_of_r_mem (z lo hi : Rat)
    (hz : 0 < z) (hlo : -1 < lo) (hhi : hi < 1)
    (h1 : lo < rFromZRatio z) (h2 : rFromZRatio z < hi) :
    zFromR lo < z ∧ z < zFromR hi := by
  have e1 : zFromR lo < zFromR (rFromZRatio z) :=
    zFromR_mono lo (rFromZRatio z) hlo
      (rFromZRatio_lt_one z hz) h1
  have e2 : zFromR (rFromZRatio z) < zFromR hi :=
    zFromR_mono (rFromZRatio z) hi
      (neg_one_lt_rFromZRatio z hz) hhi h2
  rw [zFromR_rFromZRatio z (by grind) (by grind)] at e1 e2
  exact ⟨e1, e2⟩

/-- Saturation: at ratio at least 9, bounce is at least 4/5;
    at ratio at least 99, at least 49/50. High contrast saturates
    toward total reflection but never reaches it at finite ratio. -/
theorem r_ge_of_ratio_ge_nine (z : Rat) (hz : 9 ≤ z) :
    4 / 5 ≤ rFromZRatio z := by
  by_cases hc : z = 9
  · rw [hc]; unfold rFromZRatio; grind
  · have h := rFromZRatio_mono 9 z (by grind) (by grind)
    have he : rFromZRatio 9 = 4 / 5 := by
      unfold rFromZRatio; grind
    rw [he] at h; grind

theorem r_ge_of_ratio_ge_99 (z : Rat) (hz : 99 ≤ z) :
    49 / 50 ≤ rFromZRatio z := by
  by_cases hc : z = 99
  · rw [hc]; unfold rFromZRatio; grind
  · have h := rFromZRatio_mono 99 z (by grind) (by grind)
    have he : rFromZRatio 99 = 49 / 50 := by
      unfold rFromZRatio; grind
    rw [he] at h; grind

/-- Small-contrast regime: ratio within a factor `1 + d` of matched
    gives bounce below `d / 2`. Weak steps bounce weakly, with an
    explicit constant. -/
theorem r_lt_of_ratio_close (z d : Rat)
    (hz : 0 < z) (hd : 0 < d) (h : z < 1 + d) :
    rFromZRatio z < d / 2 := by
  by_cases hc : z ≤ 1
  · have h1 : rFromZRatio z ≤ 0 := by
      unfold rFromZRatio
      apply div_le_zero_of_nonpos _ _ _ (by grind)
      grind
    grind
  · have hmono := rFromZRatio_mono z (1 + d) hz h
    have he : rFromZRatio (1 + d) = d / (2 + d) := by
      unfold rFromZRatio; grind
    rw [he] at hmono
    have hlt : d / (2 + d) < d / 2 := by
      apply div_lt_div_of_cross _ _ _ _ (by grind) (by grind)
      have := Rat.mul_lt_mul_of_pos_left (show (2 : Rat) < 2 + d by grind) hd
      grind
    grind

end

end LeanPool.BounceInterface
