/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.RowGeometry
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Useful
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import Mathlib.Analysis.SpecificLimits.Basic

/-! Scale, cut, and mesh bounds for the choice of constants in y:main. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Filter
open scoped NNReal ENNReal

theorem yMain_dyadic_radius {h₀ : ℝ} (hh₀ : h₀ < 1 / 10000) {k r : ℕ}
    (hk : 2 ≤ k) (hr : r ∈ markRadii h₀ k) :
    ∃ s : ℕ, 0 < s ∧ r = 2 * s * k ^ 19 := by
  obtain ⟨j, _, he, hl, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
  cases j with
  | zero =>
    rw [pow_zero, one_mul] at he
    have hkR : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    rw [he, Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 20,
      ← Real.rpow_mul (zero_le_one.trans hkR.le), ← Real.rpow_natCast (k : ℝ) 19] at hl
    have hx : (19 : ℝ) < (20 : ℕ) * (1 - h₀ / 4) := by norm_num; linarith
    exact ((not_lt_of_ge hl) (Real.rpow_lt_rpow_of_exponent_lt hkR hx)).elim
  | succ j =>
    exact ⟨2 ^ j, by positivity, by rw [he, pow_succ, mul_comm (2 ^ j) 2]⟩

theorem yMain_eventually_width (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ s : ℝ, (k : ℝ) ^ 19 ≤ s → 1 ≤ scaleW μ s t := by
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / c)
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro k hk t ht s hs
  have hk₁ : 1 ≤ (k : ℝ) := by
    exact_mod_cast (show 1 ≤ k from le_trans (by decide : 1 ≤ 2) ((le_max_left _ _).trans hk))
  have hk4 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 19 := pow_le_pow_right₀ hk₁ (by decide)
  have hs₁ : 1 ≤ s := (one_le_pow₀ hk₁).trans (hk4.trans hs)
  have hroot : (k : ℝ) ≤ s ^ (1 / 4 : ℝ) := by
    have hm := Real.rpow_le_rpow (by positivity : 0 ≤ (k : ℝ) ^ 4) (hk4.trans hs)
      (by norm_num : 0 ≤ (1 / 4 : ℝ))
    rwa [← Real.rpow_natCast (k : ℝ) 4, ← Real.rpow_mul (zero_le_one.trans hk₁),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hm
  have hck : 1 ≤ c * k := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hN.trans (by exact_mod_cast (le_max_right 2 N).trans hk))
  have hQ := hck.trans ((mul_le_mul_of_nonneg_left hroot hc.le).trans (hg t ht 1 s le_rfl hs₁).2.2)
  rw [scaleW]
  nlinarith only [hQ]

theorem yMain_witness_cut_bound {L : ℕ} (hL : 0 < L) (s : ℕ) (o : Site) (u : ℝ)
    (hu : u = -2 ∨ u = -1 / 2 ∨ u = 1 / 2 ∨ u = 2) :
    |((scaledCut L (2 * s * L) o u - o.1 : ℤ) : ℝ) * L| ≤ 3 * (2 * s * L) := by
  have hL' : (L : ℝ) ≠ 0 := by positivity
  have hr : 0 ≤ (2 : ℝ) * s * L := by positivity
  have he (v : ℤ) (hv : u * (2 * s * L) = (v : ℝ) * L) (hu' : |u| ≤ 3) :
      |((scaledCut L (2 * s * L) o u - o.1 : ℤ) : ℝ) * L| ≤ 3 * (2 * s * L) := by
    rw [upper_scaledCut_eq L o u v hL' hv, add_sub_cancel_left, ← hv, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right hu' hr
  rcases hu with rfl | rfl | rfl | rfl
  · exact he (-4 * (s : ℤ)) (by push_cast; ring) (by norm_num)
  · exact he (-(s : ℤ)) (by push_cast; ring) (by norm_num)
  · exact he (s : ℤ) (by push_cast; ring) (by norm_num)
  · exact he (4 * (s : ℤ)) (by push_cast; ring) (by norm_num)

theorem yMain_eventually_dyadic {hbar : ℝ} (hhbar : 0 < hbar) :
    ∃ j₀ : ℕ, 4 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      0 < (2 : ℝ)⁻¹ ^ j ∧ (2 : ℝ)⁻¹ ^ j ≤ hbar ∧ (2 : ℝ)⁻¹ ^ j < 1 / 16 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1
    (h.eventually_lt_const (lt_min hhbar (by norm_num : (0 : ℝ) < 1 / 16)))
  exact ⟨max 4 j₀, le_max_left _ _, fun j hj =>
    ⟨by positivity, (hj₀ j ((le_max_right _ _).trans hj)).le.trans (min_le_left _ _),
      (hj₀ j ((le_max_right _ _).trans hj)).trans_le (min_le_right _ _)⟩⟩

end FPPCurvature
