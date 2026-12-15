/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dimension from the small-ball probability in C173

The bounds used in Eq. (11) of the selected manuscript determine both the lower
support endpoint of the extracted scalar and the dimension, without a known
shift or known positive coefficients in the extracted quadratic.
-/

@[expose] public section

namespace C173.SmallBall

/-- Two-sided small-ball bounds at `c` for the real-valued cumulative probability `F`. -/
def HasSmallBallExponent (F : ℝ → ℝ) (c exponent : ℝ) : Prop :=
  ∃ lower upper radius : ℝ, 0 < lower ∧ 0 < upper ∧ 0 < radius ∧
    ∀ ε : ℝ, 0 < ε → ε < radius →
      lower * ε ^ exponent ≤ F (c + ε) ∧ F (c + ε) ≤ upper * ε ^ exponent

private theorem cutoff_le {F : ℝ → ℝ} {c d exponent : ℝ}
    (hF : HasSmallBallExponent F c exponent) (hzero : ∀ t < d, F t = 0) : d ≤ c := by
  by_contra! hcd
  obtain ⟨lower, _upper, radius, hlower, _hupper, hradius, hbound⟩ := hF
  let ε := min (d - c) radius / 2
  have hmin : 0 < min (d - c) radius := lt_min (sub_pos.mpr hcd) hradius
  have hε : 0 < ε := half_pos hmin
  have hεr : ε < radius := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hεd : ε < d - c := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hpos : 0 < F (c + ε) :=
    lt_of_lt_of_le (mul_pos hlower (Real.rpow_pos_of_pos hε _)) (hbound ε hε hεr).1
  exact hpos.ne' (hzero (c + ε) (by linarith))

/-- The lower support endpoint is determined even when the shift has unknown sign. -/
theorem endpoint_eq_of_same_cdf {F G : ℝ → ℝ} {c d α β : ℝ} (hsame : F = G)
    (hFzero : ∀ t < c, F t = 0) (hGzero : ∀ t < d, G t = 0)
    (hF : HasSmallBallExponent F c α) (hG : HasSmallBallExponent G d β) : c = d := by
  subst G
  exact le_antisymm (cutoff_le hG hFzero) (cutoff_le hF hGzero)

private theorem exponent_le {F : ℝ → ℝ} {c α β : ℝ}
    (hF : HasSmallBallExponent F c α) (hG : HasSmallBallExponent F c β) : β ≤ α := by
  by_contra! hab
  obtain ⟨lower, _upper, radius, hlower, _hupper, hradius, hbound⟩ := hF
  obtain ⟨_lower', upper', radius', _hlower', hupper', hradius', hbound'⟩ := hG
  let ratioRadius := (lower / upper') ^ (β - α)⁻¹
  have hgap : 0 < β - α := sub_pos.mpr hab
  have hratio : 0 < lower / upper' := div_pos hlower hupper'
  have hratioRadius : 0 < ratioRadius := Real.rpow_pos_of_pos hratio _
  let ε := min (min radius radius') ratioRadius / 2
  have hmin : 0 < min (min radius radius') ratioRadius :=
    lt_min (lt_min hradius hradius') hratioRadius
  have hε : 0 < ε := half_pos hmin
  have hεrr' : ε < min radius radius' := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hεr : ε < radius := hεrr'.trans_le (min_le_left _ _)
  have hεr' : ε < radius' := hεrr'.trans_le (min_le_right _ _)
  have hεratio : ε < ratioRadius := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hsmall : ε ^ (β - α) < lower / upper' := by
    calc
      ε ^ (β - α) < ratioRadius ^ (β - α) := Real.rpow_lt_rpow hε.le hεratio hgap
      _ = lower / upper' := Real.rpow_inv_rpow hratio.le hgap.ne'
  have hlarge : lower * ε ^ α ≤ upper' * ε ^ β :=
    (hbound ε hε hεr).1.trans (hbound' ε hε hεr').2
  have hlarge' : lower ≤ upper' * ε ^ (β - α) := by
    rw [Real.rpow_sub hε, ← mul_div_assoc]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hε α)).2 hlarge
  have hsmall' := (lt_div_iff₀ hupper').mp hsmall
  rw [mul_comm] at hsmall'
  exact (not_lt_of_ge hlarge') hsmall'

/-- Different exponents cannot both satisfy two-sided bounds for the same cumulative probability. -/
theorem exponent_eq {F : ℝ → ℝ} {c α β : ℝ}
    (hF : HasSmallBallExponent F c α) (hG : HasSmallBallExponent F c β) : α = β :=
  le_antisymm (exponent_le hG hF) (exponent_le hF hG)

/-- Equal scalar laws with the Eq. (11) bounds have the same shift and dimension. -/
theorem endpoint_dimension_eq_of_same_cdf {F G : ℝ → ℝ} {c d : ℝ} {n m : ℕ}
    (hsame : F = G) (hFzero : ∀ t < c, F t = 0) (hGzero : ∀ t < d, G t = 0)
    (hF : HasSmallBallExponent F c ((n : ℝ) / 2))
    (hG : HasSmallBallExponent G d ((m : ℝ) / 2)) : c = d ∧ n = m := by
  have hcd := endpoint_eq_of_same_cdf hsame hFzero hGzero hF hG
  refine ⟨hcd, ?_⟩
  subst G
  subst d
  have he := exponent_eq hF hG
  exact_mod_cast (show (n : ℝ) = (m : ℝ) by linarith)

end C173.SmallBall
