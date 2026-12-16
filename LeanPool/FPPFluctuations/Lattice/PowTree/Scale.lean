/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent

/-! Scale comparisons for each of the two rounded step directions. -/

public section

namespace FPPLattice

open CurvatureVariance

theorem powTree_envelopes_le_error_scale (μ : PtNorm 1) {n : ℕ} (hn : 1 ≤ n) {t w : ℝ}
    (ht : |t| ≤ 3 / 2) (hw : 0 ≤ w) (hwn : w ≤ n / 4)
    (hd : DifferentiableAt ℝ (slopeCost μ) t) {v : ℝ}
    (hv : v = t - w / (2 * n) ∨ v = t + w / (2 * n)) :
    envelopeB μ (1 / 10) 1 n v ≤ powErrorScale μ n t w := by
  let a := w / (2 * n)
  obtain ⟨hl, hr⟩ := powTree_boundary_slopes hn ht hw hwn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨c, _, hc, _, hB⟩ := envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
  have hlo : 0 ≤ envelopeB μ (1 / 10) 1 n (t - a) :=
    (show 0 ≤ c * 1 ^ 2 * (n : ℝ) ^ (1 / 10 : ℝ) by positivity).trans
      (hB _ (hl.trans (by norm_num)) 1 n le_rfl hn₁).1
  have hhi : 0 ≤ envelopeB μ (1 / 10) 1 n (t + a) :=
    (show 0 ≤ c * 1 ^ 2 * (n : ℝ) ^ (1 / 10 : ℝ) by positivity).trans
      (hB _ (hr.trans (by norm_num)) 1 n le_rfl hn₁).1
  have he : 0 ≤ slopeCost μ (t - a) - slopeCost μ t + deriv (slopeCost μ) t * a := by
    have hs := powTree_slope_support μ hd (t - a)
    rw [sub_sub_cancel_left, mul_neg] at hs
    linarith only [hs]
  have hE : 0 ≤ (n : ℝ) * max
      (slopeCost μ (t - a) - slopeCost μ t + deriv (slopeCost μ) t * a)
      (slopeCost μ (t + a) - slopeCost μ t - deriv (slopeCost μ) t * a) :=
    mul_nonneg (Nat.cast_nonneg n) (he.trans (le_max_left ..))
  unfold powErrorScale
  rcases hv with rfl | rfl
  · exact (le_add_of_nonneg_left hE).trans (le_add_of_nonneg_right hhi)
  · exact le_add_of_nonneg_left (add_nonneg hE hlo)

/-- Time comparison and slope shift account for one step whose rounded displacement
is `(m,y)`, including the bounded change of slope caused by rounding. -/
theorem powTree_envelope_step_le (μ : PtNorm 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ}, 1 ≤ m → m ≤ n →
      ∀ {s v y : ℝ}, 0 ≤ s → (m : ℝ) ≤ 2 * s → |y - m * v| ≤ 3 →
      envelopeB μ (1 / 10) 1 m (y / m) ≤
        C * ((s / n) ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 n v + 1) := by
  let ρ : ℝ := 1 / 10
  have hρ : 0 < ρ := by norm_num [ρ]
  have hρ' : ρ ≤ 1 / 2 := by norm_num [ρ]
  obtain ⟨K, hK, hshift⟩ := envelopeB_shift μ hρ hρ'
  let D := (2 : ℝ) ^ ρ
  have hD : 0 < D := by positivity
  refine ⟨K * (D + 2), by positivity, ?_⟩
  intro n m hm hmn s v y hs hms hy
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn₀ := hm₀.trans_le hmn'
  have hdeg : (m : ℝ) * |y / m - v| ≤ 3 := by
    have he : (m : ℝ) * (y / m - v) = y - m * v := by
      field_simp
    rw [← show |(m : ℝ) * (y / m - v)| = (m : ℝ) * |y / m - v| by
      rw [abs_mul, abs_of_pos hm₀], he]
    exact hy
  have hr : Real.sqrt ((m : ℝ) * |y / m - v|) ≤ 2 := by
    calc
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (hdeg.trans (by norm_num))
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hratio : 1 ≤ (n : ℝ) / m := (one_le_div hm₀).mpr hmn'
  have hcmp := (envelopeB_time μ hρ hρ' zero_lt_one hm₁ hratio v).1
  rw [div_mul_cancel₀ _ hm₀.ne'] at hcmp
  have hmul : envelopeB μ ρ 1 m v ≤ ((m : ℝ) / n) ^ ρ * envelopeB μ ρ 1 n v := by
    have hpos : 0 < ((n : ℝ) / m) ^ ρ := Real.rpow_pos_of_pos (div_pos hn₀ hm₀) _
    have hinv : ((m : ℝ) / n) ^ ρ = (((n : ℝ) / m) ^ ρ)⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [hinv, ← div_eq_inv_mul]
    exact (le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hcmp)
  have hB : 0 ≤ envelopeB μ ρ 1 n v := (by
    obtain h := scaleRA_le_envelopeB μ hρ zero_lt_one (hm₁.trans hmn') v
    exact (scaleRA_spec μ zero_lt_one hn₀ v).1.le.trans h)
  have hpow : ((m : ℝ) / n) ^ ρ ≤ D * (s / n) ^ ρ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hs hn₀.le), ← mul_div_assoc]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hms hn₀.le) hρ.le
  let A := (s / n) ^ ρ * envelopeB μ ρ 1 n v
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (div_nonneg hs hn₀.le) _) hB
  have h1 : envelopeB μ ρ 1 m v ≤ D * A :=
    hmul.trans ((mul_le_mul_of_nonneg_right hpow hB).trans_eq (mul_assoc ..))
  have h2 := hshift v (y / m) 1 m zero_lt_one hm₁
  rw [one_mul] at h2
  exact h2.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 hr) hK.le).trans (by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    nlinarith only [hA, hD]))

end FPPLattice
