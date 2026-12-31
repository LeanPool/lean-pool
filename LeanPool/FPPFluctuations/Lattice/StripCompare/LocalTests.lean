/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Free passage time tests at a common lower cutoff, uniform over a finite vertex set. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

private theorem stripCompare_sqrt_mul_sqrt (r : ℝ) (hr : 0 < r) :
    Real.sqrt (r * Real.sqrt r) = r ^ (3 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_comm r (r ^ (1 / 2 : ℝ)), ← Real.rpow_add_one
    hr.ne', ← Real.rpow_mul hr.le]
  congr 1
  norm_num

private theorem stripCompare_sqrt_log_le (r : ℝ) (hr : 1 ≤ r) :
    Real.sqrt r * Real.log (2 + r) ≤ 12 * r ^ (3 / 4 : ℝ) := by
  have hr₀ : 0 ≤ r := by linarith
  have hlog := Real.log_le_rpow_div (x := 2 + r) (ε := 1 / 4) (by linarith) (by norm_num)
  have hpow : (2 + r) ^ (1 / 4 : ℝ) ≤ 3 * r ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ (3 * r) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr₀]
        gcongr
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 / 4 : ℝ) ≤
            1)
  have hlog' : Real.log (2 + r) ≤ 12 * r ^ (1 / 4 : ℝ) := by
    linarith only [hlog, hpow]
  have hmul := mul_le_mul_of_nonneg_left hlog' (Real.sqrt_nonneg r)
  calc
    _ ≤ Real.sqrt r * (12 * r ^ (1 / 4 : ℝ)) := hmul
    _ = _ := by
      rw [mul_left_comm, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith : 0 < r)]
      congr 2
      norm_num

/-- All pairs in a prescribed finite vertex set pass the free time-constant test with
a common lower cutoff `R`. The pointwise tolerance grows as the three-quarter power
of the larger of the cutoff and the pair distance. -/
theorem measure_exists_abs_passageTime_sub_timeConstant_gt_of_mem_finset_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ (μ : PtNorm 1), IsTimeConstant P μ →
      ∀ (R : ℝ), 1 ≤ R → ∀ (S : Finset (Vertex 1)),
        P {ω | ∃ x ∈ S, ∃ y ∈ S,
            K * (max R ‖point y - point x‖) ^ (3 / 4 : ℝ) <
              |(passageTime ω x y : ℝ) - μ.val (point y - point x)|} ≤
          ENNReal.ofReal ((S.card : ℝ) ^ 2 * Real.exp (-Real.sqrt R)) := by
  classical
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨B, hB, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let K := 2 * A + 12 * B
  refine ⟨K, by dsimp [K]; positivity, fun P _ hP μ hμ R hR S => ?_⟩
  let Bad (x y : Vertex 1) := {ω : Config 1 |
    K * (max R ‖point y - point x‖) ^ (3 / 4 : ℝ) <
      |(passageTime ω x y : ℝ) - μ.val (point y - point x)|}
  have hpair (x y : Vertex 1) : P (Bad x y) ≤ ENNReal.ofReal (Real.exp (-Real.sqrt R)) := by
    by_cases hxy : x = y
    · subst y
      have hbad : Bad x x = ∅ := by
        ext ω
        simp only [Bad, mem_ofPred_eq, sub_self, map_zero, norm_zero,
        CurvatureVariance.Infra.FPP.passageTime_self,
          NNReal.coe_zero, abs_zero, mem_empty_iff_false, iff_false, not_lt]
        exact mul_nonneg (by dsimp [K]; positivity) (Real.rpow_nonneg (le_max_right _ _) _)
      simp [hbad]
    let d := ‖point y - point x‖
    let r := max R d
    have hr : 1 ≤ r := hR.trans (le_max_left _ _)
    have hrd : d ≤ r := le_max_right _ _
    have hr₀ : 0 ≤ r := by linarith
    have hs : 1 ≤ Real.sqrt r := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr
    have hconc' := hconc P hP x y hxy (Real.sqrt r) hs
    obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ x y hxy
    have hmean' : |(∫ ω, (passageTime ω x y : ℝ) ∂P) - μ.val (point y - point x)| ≤
        12 * B * r ^ (3 / 4 : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      have hg : Real.sqrt d * Real.log (2 + d) ≤ Real.sqrt r * Real.log (2 + r) := by
        exact mul_le_mul (Real.sqrt_le_sqrt hrd)
          (Real.log_le_log (show 0 < 2 + d by dsimp [d]; positivity) (by linarith))
          (Real.log_nonneg (show 1 ≤ 2 + d by dsimp [d]; linarith only [norm_nonneg (point y - point
          x)])) (Real.sqrt_nonneg _)
      have hh := mul_le_mul_of_nonneg_left (hg.trans (stripCompare_sqrt_log_le r hr)) hB.le
      change _ ≤ μ.val (point y - point x) + B * Real.sqrt d * Real.log (2 + d) at hhi
      rw [mul_assoc] at hhi
      linarith only [hhi, hh]
    have hthreshold : A * (Real.sqrt (d * Real.sqrt r) + Real.sqrt r) ≤
        2 * A * r ^ (3 / 4 : ℝ) := by
      have hs' : Real.sqrt (d * Real.sqrt r) ≤ r ^ (3 / 4 : ℝ) := by
        rw [← stripCompare_sqrt_mul_sqrt r (by linarith)]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hrd (Real.sqrt_nonneg _))
      have hs'' : Real.sqrt r ≤ r ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hs' hs'') hA.le]
    refine (measure_mono ?_).trans (hconc'.trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (le_max_left _ _))))))
    intro ω hω
    change A * (Real.sqrt (d * Real.sqrt r) + Real.sqrt r) <
      |(passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P|
    apply lt_of_not_ge
    intro hω'
    have htri := abs_sub_le (passageTime ω x y : ℝ)
      (∫ ω', (passageTime ω' x y : ℝ) ∂P) (μ.val (point y - point x))
    change K * r ^ (3 / 4 : ℝ) < _ at hω
    change _ ≤ A * (Real.sqrt (d * Real.sqrt r) + Real.sqrt r) at hω'
    dsimp [K] at hω
    linarith only [htri, hω, hω', hmean', hthreshold]
  have hsub : {ω | ∃ x ∈ S, ∃ y ∈ S,
      K * (max R ‖point y - point x‖) ^ (3 / 4 : ℝ) <
        |(passageTime ω x y : ℝ) - μ.val (point y - point x)|} ⊆
      ⋃ xy ∈ S ×ˢ S, Bad xy.1 xy.2 := by
    rintro ω ⟨x, hx, y, hy, hω⟩
    exact mem_iUnion₂.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hω⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ xy ∈ S ×ˢ S, ENNReal.ofReal (Real.exp (-Real.sqrt R)) :=
      Finset.sum_le_sum fun xy _ => hpair xy.1 xy.2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
      positivity)]
      simp [Finset.card_product, pow_two]

end FPPLattice

end
