/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.Arrays.SquareCount
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A simultaneous lower passage-time estimate from a prescribed strip source. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP CurvatureVariance.Infra.Arrays

theorem pow_point_vtx_sub (i j k : ℤ) :
    point (vtx i (k + j)) - point (vtx 0 k) = pt2 (i : ℝ) (j : ℝ) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change (i : ℝ) - (0 : ℤ) = i
    simp
  · apply PiLp.ext
    intro l
    change ((k + j : ℤ) : ℝ) - (k : ℝ) = j
    push_cast
    ring

private theorem pow_pt2_basis (a b : ℝ) : pt2 a b = a • pt2 1 0 + b • pt2 0 1 := by
  rw [apGeom_pt2_smul, apGeom_pt2_smul, mul_one, mul_zero, mul_zero, mul_one]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change a = a + 0
    rw [add_zero]
  · apply PiLp.ext
    intro j
    change b = 0 + b
    rw [zero_add]

theorem pow_norm_pt2_le (a b : ℝ) : ‖pt2 a b‖ ≤ |a| + |b| := by
  rw [pow_pt2_basis]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, apGeom_pt2_norm, apGeom_pt2_norm]
  norm_num

theorem pow_timeConstant_pt2_lower (μ : PtNorm 1) (a b : ℝ) :
    μ.val (pt2 0 1) * |b| - μ.val (pt2 1 0) * |a| ≤ μ.val (pt2 a b) := by
  have he : b • pt2 0 1 = pt2 a b - a • pt2 1 0 := by
    conv_rhs => rw [pow_pt2_basis]
    abel
  have h := map_add_le_add μ.val (pt2 a b) (-(a • pt2 1 0))
  rw [← sub_eq_add_neg, ← he, map_neg_eq_map, map_smul_eq_mul, map_smul_eq_mul,
    Real.norm_eq_abs, Real.norm_eq_abs] at h
  linarith only [h]

private theorem pow_sqrt_bound (L v η : ℝ) (hL : 0 ≤ L) (hv : 0 ≤ v) (hη : 0 < η) :
    Real.sqrt (L * v) ≤ η * L + v / (4 * η) := by
  have he : 4 * η * (η * L + v / (4 * η) - Real.sqrt (L * v)) =
      (2 * η * Real.sqrt L - Real.sqrt v) ^ 2 := by
    rw [Real.sqrt_mul hL]
    field_simp
    nlinarith only [Real.sq_sqrt hL, Real.sq_sqrt hv]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he ▸ sq_nonneg _) (by positivity))

private theorem pow_sum_coordinate_tail {δ u : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (∑' z : ℤ × ℤ, ENNReal.ofReal
      (Real.exp (-(δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)| + u))))) ≤
      ENNReal.ofReal ((16 / δ) ^ 2 * Real.exp (-(δ * u))) := by
  let G := fun i : ℤ => ENNReal.ofReal (Real.exp (-δ * |(i : ℝ)|))
  let U := ENNReal.ofReal (Real.exp (-(δ * u)))
  have he (z : ℤ × ℤ) :
      ENNReal.ofReal (Real.exp (-(δ * (|(z.1 : ℝ)| + |(z.2 : ℝ)| + u)))) =
        U * (G z.1 * G z.2) := by
    dsimp [U, G]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  have hG : ∑' i, G i ≤ ENNReal.ofReal (16 / δ) := tsum_int_ofReal_exp_neg_abs_le hδ hδ₁
  have hprod : U * ((∑' i, G i) * (∑' i, G i)) ≤
      U * (ENNReal.ofReal (16 / δ) * ENNReal.ofReal (16 / δ)) := by gcongr
  refine hprod.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 16 / δ),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  ring

/-- A linear error with arbitrarily small spatial coefficient, uniformly over all targets.
The remaining additive error has an exponential tail. -/
theorem pow_measure_exists_lower_failure (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B K δ : ℝ, 0 < B ∧ 0 < K ∧ 0 < δ ∧
      ∀ (k : ℤ) (u : ℝ), 0 ≤ u →
        P {ω | ∃ z : ℤ × ℤ,
          (passageTime ω (vtx 0 k) (vtx z.1 (k + z.2)) : ℝ) <
            μ.val (pt2 (z.1 : ℝ) (z.2 : ℝ)) -
              ε * (|(z.1 : ℝ)| + |(z.2 : ℝ)|) - B * (1 + u)} ≤
          ENNReal.ofReal (K * Real.exp (-(δ * u))) := by
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let η := ε / (2 * A)
  let B := A * (1 + 1 / (4 * η))
  let δ := min 1 (ε / (2 * B))
  have hη : 0 < η := by dsimp [η]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hηeq : A * η = ε / 2 := by dsimp [η]; field_simp
  have hδB : B * δ ≤ ε / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp
      (min_le_right (1 : ℝ) (ε / (2 * B)))
    change δ * (2 * B) ≤ ε at hh
    linarith only [hh]
  refine ⟨B, (16 / δ) ^ 2, δ, hB, by positivity, hδ, ?_⟩
  intro k u hu
  let E := fun z : ℤ × ℤ => {ω : Config 1 |
    (passageTime ω (vtx 0 k) (vtx z.1 (k + z.2)) : ℝ) <
      μ.val (pt2 (z.1 : ℝ) (z.2 : ℝ)) - ε * (|(z.1 : ℝ)| + |(z.2 : ℝ)|) - B * (1 + u)}
  have hsub : {ω | ∃ z, ω ∈ E z} ⊆ ⋃ z, E z := fun _ h => mem_iUnion.mpr h
  refine (measure_mono hsub).trans ((measure_iUnion_le E).trans
    ((tsum_le_tsum fun z => ?_).trans (pow_sum_coordinate_tail hδ (min_le_left _ _))))
  let x := vtx 0 k
  let y := vtx z.1 (k + z.2)
  let L : ℝ := |(z.1 : ℝ)| + |(z.2 : ℝ)|
  let v : ℝ := 1 + δ * (L + u)
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hv : 1 ≤ v := le_add_of_nonneg_right (mul_nonneg hδ.le (add_nonneg hL hu))
  have ht : A * (Real.sqrt (‖point y - point x‖ * v) + v) ≤ ε * L + B * (1 + u) := by
    have hnorm : ‖point y - point x‖ ≤ L :=
      (pow_point_vtx_sub z.1 z.2 k).symm ▸ pow_norm_pt2_le _ _
    have hv₀ := zero_le_one.trans hv
    have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hnorm hv₀)
    calc
      _ ≤ A * ((η * L + v / (4 * η)) + v) := by
        gcongr
        exact hs.trans (pow_sqrt_bound L v η hL hv₀ hη)
      _ = ε / 2 * L + B * v := by
        rw [← hηeq]
        dsimp [B]
        ring
      _ ≤ _ := by
        dsimp [v]
        have hδ₁ : δ ≤ 1 := min_le_left _ _
        nlinarith only [mul_le_mul_of_nonneg_right hδB hL,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₁ hB.le) hu]
  by_cases hxy : x = y
  · have he : pt2 (z.1 : ℝ) (z.2 : ℝ) = 0 := by
      rw [← pow_point_vtx_sub z.1 z.2 k]
      change point y - point x = 0
      rw [← hxy, sub_self]
    have hn : E z = ∅ := by
      ext ω
      change ((passageTime ω x y : ℝ) < _ - ε * L - B * (1 + u)) ↔ False
      rw [← hxy, passageTime_self, NNReal.coe_zero, he, map_zero, iff_false, not_lt]
      nlinarith only [mul_nonneg hε.le hL, mul_nonneg hB.le (by linarith : 0 ≤ 1 + u)]
    rw [hn, measure_empty]
    exact bot_le
  · refine (measure_mono ?_).trans ((hconc P hP x y hxy v hv).trans ?_)
    · intro ω hω
      have hm := (hmean P hP μ hμ x y hxy).1
      change μ.val (point (vtx z.1 (k + z.2)) - point (vtx 0 k)) ≤ _ at hm
      rw [pow_point_vtx_sub z.1 z.2 k] at hm
      change (passageTime ω x y : ℝ) < _ - ε * L - B * (1 + u) at hω
      change _ < |(passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P|
      have hlt : A * (Real.sqrt (‖point y - point x‖ * v) + v) <
          -((passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P) := by
        linarith only [ht, hm, hω]
      exact hlt.trans_le (neg_le_abs _)
    · apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      dsimp [v, L]
      linarith only

end FPPLattice
