/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centerlem.Construction
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Centerlem: Step1 -/

public section

namespace PLaplace.Paper.centerlem

variable {n : ℕ}

private theorem capped_coefficient_mul_len {p : ℝ} (hp : 2 < p) (z : Fin n → ℝ) :
    min (len z ^ (p - 2)) ((3 : ℝ) ^ (p - 1) * (len z)⁻¹) * len z =
      min (len z ^ (p - 1)) ((3 : ℝ) ^ (p - 1)) := by
  by_cases hz : len z = 0
  · rw [hz, mul_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0),
      min_eq_left (Real.rpow_nonneg (by norm_num) _)]
  · rw [min_mul_of_nonneg _ _ (len_nonneg z), ← Real.rpow_add_one hz,
      show p - 2 + 1 = p - 1 by ring, mul_assoc, inv_mul_cancel₀ hz, mul_one]

private theorem capped_power_on_ball {p : ℝ} (hp : 2 < p) (z : Fin n → ℝ)
    (hz : len z ≤ 3) : cappedPower p z = len z ^ (p - 2) • z := by
  by_cases hz₀ : len z = 0
  · have hz' : z = 0 := norm_eq_zero.mp (le_antisymm (hz₀ ▸ norm_le_len z) (norm_nonneg z))
    simp [hz', cappedPower]
  · have hpos : 0 < len z := lt_of_le_of_ne (len_nonneg z) (Ne.symm hz₀)
    unfold cappedPower
    congr 1
    apply min_eq_left
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, ← Real.rpow_add_one hz₀,
      show p - 2 + 1 = p - 1 by ring]
    exact Real.rpow_le_rpow hpos.le hz (by linarith)

private theorem dot_self_eq_len_sq (z : Fin n → ℝ) : dot z z = len z ^ 2 := by
  rw [len_eq_sqrt, Real.sq_sqrt (dot_self_nonneg z)]

private theorem dot_pair_radial (u v : Fin n → ℝ) (s t : ℝ) :
    dot (s • u - t • v) (u - v) =
      s * len u ^ 2 + t * len v ^ 2 - (s + t) * dot u v := by
  have swap (a b : Fin n → ℝ) : dot a b = dot b a := by
    simp only [dot, mul_comm]
  have scale (a b : Fin n → ℝ) (c : ℝ) : dot (c • a) b = c * dot a b := by
    rw [swap, dot_smul, swap b a]
  rw [dot_sub_sub, scale, scale, scale, scale, dot_self_eq_len_sq, dot_self_eq_len_sq,
    swap v u]
  ring

private theorem len_sub_sq (u v : Fin n → ℝ) :
    len (u - v) ^ 2 = len u ^ 2 + len v ^ 2 - 2 * dot u v := by
  rw [← dot_self_eq_len_sq]
  simpa only [one_smul, (by norm_num : (1 : ℝ) + 1 = 2), one_mul] using
    dot_pair_radial u v 1 1

private theorem sum_rpow_le (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hm : 0 ≤ max a b := ha.trans (le_max_left _ _)
  have hsum : a + b ≤ 2 * max a b := by
    linarith only [le_max_left a b, le_max_right a b]
  calc
    _ ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) hsum hq
    _ = (2 : ℝ) ^ q * (max a b) ^ q := Real.mul_rpow (by norm_num) hm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)

/-- `centerlem#step1`: the capped radial map is monotone, with the
weighted lower bound (monoT2) for pairs in the closed ball of radius three. -/
theorem step1 (p : ℝ) (hp : 2 < p) {n : ℕ} :
    let τ := fun t : ℝ => min (t ^ (p - 1)) ((3 : ℝ) ^ (p - 1))
    ∀ z₁ z₂ : Fin n → ℝ,
      (τ (len z₁) - τ (len z₂)) * (len z₁ - len z₂) ≤
        dot (cappedPower p z₁ - cappedPower p z₂) (z₁ - z₂) ∧
      0 ≤ (τ (len z₁) - τ (len z₂)) * (len z₁ - len z₂) ∧
      (len z₁ ≤ 3 → len z₂ ≤ 3 →
        (2 : ℝ) ^ (1 - p) * (len z₁ + len z₂) ^ (p - 2) * len (z₁ - z₂) ^ (2 : ℕ) ≤
          dot (cappedPower p z₁ - cappedPower p z₂) (z₁ - z₂)) := by
  intro τ u v
  have hp₁ : 0 ≤ p - 1 := by linarith
  have hp₂ : 0 ≤ p - 2 := by linarith
  have hr₁ := len_nonneg u
  have hr₂ := len_nonneg v
  refine ⟨?_, ?_, ?_⟩
  · let c (z : Fin n → ℝ) := min (len z ^ (p - 2)) ((3 : ℝ) ^ (p - 1) * (len z)⁻¹)
    have hc (z : Fin n → ℝ) : 0 ≤ c z :=
      le_min (Real.rpow_nonneg (len_nonneg z) _) (mul_nonneg
        (Real.rpow_nonneg (by norm_num) _) (inv_nonneg.mpr (len_nonneg z)))
    have hτ (z : Fin n → ℝ) : c z * len z = τ (len z) := capped_coefficient_mul_len hp z
    change _ ≤ dot (c u • u - c v • v) (u - v)
    rw [← hτ u, ← hτ v, dot_pair_radial]
    calc
      _ = c u * len u ^ 2 + c v * len v ^ 2 - (c u + c v) * (len u * len v) := by ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left (dot_le u v)
        (add_nonneg (hc u) (hc v))) _
  · have hτ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : τ a ≤ τ b :=
      min_le_min (Real.rpow_le_rpow ha hab hp₁) le_rfl
    rcases le_total (len u) (len v) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hτ hr₁ h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (hτ hr₂ h)) (sub_nonneg.mpr h)
  · intro hu hv
    let s := len u ^ (p - 2)
    let t := len v ^ (p - 2)
    have hrem : 0 ≤ (s - t) * (len u ^ 2 - len v ^ 2) := by
      rcases le_total (len u) (len v) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.rpow_le_rpow hr₁ h hp₂))
          (sub_nonpos.mpr (pow_le_pow_left₀ hr₁ h _))
      · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hr₂ h hp₂))
          (sub_nonneg.mpr (pow_le_pow_left₀ hr₂ h _))
    have hscale : (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p - 2) = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num), show 1 - p + (p - 2) = -(1 : ℝ) by ring,
        Real.rpow_neg_one, one_div]
    rw [capped_power_on_ball hp u hu, capped_power_on_ball hp v hv, dot_pair_radial]
    calc
      _ ≤ ((2 : ℝ) ^ (1 - p) * ((2 : ℝ) ^ (p - 2) * (s + t))) * len (u - v) ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_rpow_le _ _ _ hr₁ hr₂ hp₂)
            (Real.rpow_nonneg (by norm_num) _)) (sq_nonneg _)
      _ = (s + t) / 2 * len (u - v) ^ 2 := by rw [← mul_assoc, hscale]; ring
      _ ≤ (s + t) / 2 * len (u - v) ^ 2 + (s - t) * (len u ^ 2 - len v ^ 2) / 2 :=
        le_add_of_nonneg_right (div_nonneg hrem (by norm_num))
      _ = _ := by rw [len_sub_sq]; ring

end PLaplace.Paper.centerlem

end
