/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Dual
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.Strip.Comparison

/-! The uniform stretched-exponential tail for strip passage time minus free passage time
at bounded physical slope. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- g:strip (pl:2454–2456): for pairs on opposite faces with physical slope at most `M`. -/
theorem measure_stripTime_sub_passageTime_stretched_of_useful_of_inputs
    (h_strictConvex_timeConstant_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_isC1HolderOnCircle_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        IsC1HolderOnCircle μ (1 / 2))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (M : ℝ) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
      |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ M * ((y.1 - x.1 : ℤ) : ℝ) → ∀ v : ℝ, 1 ≤ v →
      P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  let L := max 1 M
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨m₀, A, c, C, hm₀, hA, hc, hC, hcut⟩ :=
    exists_measure_profileStrip_add_cutoff_le F hU P hP μ hμ
      (h_strictConvex_timeConstant_of_useful F hU P hP μ hμ)
      (h_isC1HolderOnCircle_half F hU P hP μ hμ) L hL
  let θ : ℝ := 3 / 5
  have hθ : 0 < θ := by norm_num [θ]
  let V := 2 * A * (m₀ + 1)
  let d := c / (2 * A) ^ θ
  have hd : 0 < d := by dsimp [d]; positivity
  let D := max C (Real.exp (d * V ^ θ))
  refine ⟨d, D, θ, hd, hC.trans_le (le_max_left _ _), hθ, ?_⟩
  intro x y hxy hs v hv
  have hv₀ : 0 ≤ v := zero_le_one.trans hv
  have hs' := hs.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M)
    (Int.cast_nonneg (show 0 ≤ y.1 - x.1 by omega)))
  by_cases hV : V ≤ v
  · let m := ⌈v / (2 * A)⌉₊
    have hm : v / (2 * A) ≤ (m : ℝ) := Nat.le_ceil _
    have hbase : (m₀ : ℝ) + 1 ≤ v / (2 * A) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * A)).mpr
      exact (mul_comm _ _).le.trans hV
    have hm₀' : m₀ ≤ m := by
      exact_mod_cast (show (m₀ : ℝ) ≤ m by linarith only [hm, hbase])
    have hlarge : 1 ≤ v / (2 * A) := by
      linarith only [hbase, Nat.cast_nonneg (α := ℝ) m₀]
    have hm' : (m : ℝ) < v / (2 * A) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcost : A * (m : ℝ) ≤ v := by
      have h := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ 2 * (v / (2 * A)) by linarith only [hm',
        hlarge]) hA.le
      convert h using 1
      field_simp
    have hexp : d * v ^ θ ≤ c * (m : ℝ) ^ θ := by
      calc
        _ = c * (v / (2 * A)) ^ θ := by
          rw [Real.div_rpow hv₀ (by positivity), mul_div, div_mul_eq_mul_div]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm hθ.le) hc.le
    refine le_trans (measure_mono ?_)
      ((hcut m hm₀' x y hxy hs').trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      exact hcost.trans_lt hω
    · exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (neg_le_neg hexp))
        (Real.exp_nonneg _) (hC.le.trans (le_max_left _ _))
  · calc
      _ ≤ P univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (D * Real.exp (-(d * v ^ θ))) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hpow := Real.rpow_le_rpow hv₀ (le_of_not_ge hV) hθ.le
        calc
          _ = Real.exp (d * v ^ θ) * Real.exp (-(d * v ^ θ)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow hd.le)).trans
              (le_max_right _ _)) (Real.exp_nonneg _)

end FPPCurvature

end
