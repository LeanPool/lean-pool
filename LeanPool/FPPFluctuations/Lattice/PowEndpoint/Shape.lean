/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two tilted shape functions have competitors strictly beyond the corresponding start. -/

public section

namespace FPPLattice

open CurvatureVariance Set

/-- At each of the two tilts, moving the slope a distance proportional to the
fourth power of the tilt separation lowers the shape cost by a fifth power.
The sign is (+1) for the upper-start optimizer and (-1) for the lower-start optimizer. -/
theorem pow_endpoint_tilt_competitor (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) {H : ℝ} (hH : 0 < H)
    (hHolder : ∀ s t : ℝ, |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤
      H * |s - t| ^ (1 / 4 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {p lam s σ : ℝ}, 0 < lam → (σ = 1 ∨ σ = -1) →
      |deriv (slopeCost μ) s - p| ≤ lam / 6 →
      let q := p - σ * lam / 2
      let v := s - σ * c * lam ^ 4
      ∀ t : ℝ, 0 ≤ σ * (t - s) →
        slopeCost μ v - q * v + c * lam ^ 5 / 4 ≤ slopeCost μ t - q * t := by
  let c := (12 * (H + 1))⁻¹ ^ (4 : ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := by
    refine pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_)
    nlinarith only [hH]
  refine ⟨c, hc, hc₁, fun {p lam s σ} hlam hσ hs => ?_⟩
  let d := c * lam ^ 4
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hrad : H * d ^ (1 / 4 : ℝ) ≤ lam / 12 := by
    have he : d = ((12 * (H + 1))⁻¹ * lam) ^ (4 : ℕ) := by dsimp [d, c]; rw [mul_pow]
    rw [he, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by positivity : 0 ≤ (12 * (H + 1))⁻¹ * lam)
        (by decide : (4 : ℕ) ≠ 0)]
    have hh : H ≤ H + 1 := by linarith
    have hpos : 0 < 12 * (H + 1) := by positivity
    have hden : H * lam / (12 * (H + 1)) ≤ lam / 12 := by
      apply (div_le_iff₀ hpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hh hlam.le]
    simpa only [div_eq_mul_inv, mul_right_comm, mul_assoc, mul_comm lam] using hden
  have hder (x : ℝ) (hx : |x - s| ≤ d) :
      |deriv (slopeCost μ) x - deriv (slopeCost μ) s| ≤ lam / 12 :=
    (hHolder x s).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hx (by norm_num)) hH.le).trans hrad)
  have hconv := slopeCost_convexOn μ
  rcases hσ with rfl | rfl
  · intro q v t ht
    dsimp only [q, v] at ht ⊢
    simp only [one_mul] at ht ⊢
    have hst : s ≤ t := sub_nonneg.mp ht
    have hsd := (abs_le.mp hs).1
    have hst' : slopeCost μ s - (p - lam / 2) * s ≤
        slopeCost μ t - (p - lam / 2) * t := by
      rcases hst.lt_or_eq with hst | rfl
      · have hb := hconv.deriv_le_slope (mem_univ s) (mem_univ t) hst (hd s)
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hst)] at hb
        have hmul := mul_le_mul_of_nonneg_right
          (show p - lam / 2 ≤ deriv (slopeCost μ) s by linarith only [hsd, hlam])
          (sub_nonneg.mpr hst.le)
        nlinarith only [hb, hmul]
      · rfl
    obtain ⟨x, hx, hdx⟩ := exists_deriv_eq_slope (slopeCost μ)
      (show s - d < s by linarith only [hdpos]) hd.continuous.continuousOn hd.differentiableOn
    have hdx' := (abs_le.mp (hder x (abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2,
    hdpos]⟩))).1
    rw [show s - (s - d) = d by ring, eq_div_iff hdpos.ne'] at hdx
    have hmul := mul_le_mul_of_nonneg_right
      (show p - lam / 2 + lam / 4 ≤ deriv (slopeCost μ) x by linarith only [hsd, hdx']) hdpos.le
    have hpow : c * lam ^ 5 / 4 = lam / 4 * d := by dsimp [d]; ring
    change slopeCost μ (s - d) - (p - lam / 2) * (s - d) + c * lam ^ 5 / 4 ≤ _
    rw [hpow]
    nlinarith only [hmul, hdx, hst']
  · intro q v t ht
    dsimp only [q, v] at ht ⊢
    simp only [neg_mul, one_mul, sub_neg_eq_add, neg_nonneg] at ht ⊢
    have hst : t ≤ s := sub_nonpos.mp ht
    have hsd := (abs_le.mp hs).2
    have hst' : slopeCost μ s - (p + lam / 2) * s ≤
        slopeCost μ t - (p + lam / 2) * t := by
      rcases hst.lt_or_eq with hst | rfl
      · have hb := hconv.slope_le_deriv (mem_univ t) (mem_univ s) hst (hd s)
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hb
        have hmul := mul_le_mul_of_nonneg_right
          (show deriv (slopeCost μ) s ≤ p + lam / 2 by linarith only [hsd, hlam])
          (sub_nonneg.mpr hst.le)
        nlinarith only [hb, hmul]
      · rfl
    obtain ⟨x, hx, hdx⟩ := exists_deriv_eq_slope (slopeCost μ)
      (show s < s + d by linarith only [hdpos]) hd.continuous.continuousOn hd.differentiableOn
    have hdx' := (abs_le.mp (hder x (abs_le.mpr ⟨by linarith only [hx.1, hdpos], by linarith only
    [hx.2]⟩))).2
    rw [add_sub_cancel_left, eq_div_iff hdpos.ne'] at hdx
    have hmul := mul_le_mul_of_nonneg_right
      (show deriv (slopeCost μ) x ≤ p + lam / 2 - lam / 4 by linarith only [hsd, hdx']) hdpos.le
    have hpow : c * lam ^ 5 / 4 = lam / 4 * d := by dsimp [d]; ring
    have he : s + c * lam ^ 4 = s + d := rfl
    simp only [he]
    rw [hpow]
    nlinarith only [hmul, hdx, hst']

end FPPLattice
