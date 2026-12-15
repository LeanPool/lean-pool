/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic

/-! Positivity of the response shift for large sizes. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `d = ⌊W_L⌋₊ ≥ 1` for large `k` (w:growth, D X4 `scaleR_growth`, at `L = k¹⁹`); needed for
i:equal
(`hd : 1 ≤ d`) and for the identification of the samples. -/
theorem one_le_respShift_of_useful_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP :
          IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → 1 ≤ respShift μ k t := by
  obtain ⟨c, hc, hg⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (max 1 ((1 / c) ^ (4 : ℕ)))
  refine ⟨k₀, fun k hk t ht => ?_⟩
  have hkR : max 1 ((1 / c) ^ (4 : ℕ)) ≤ (k : ℝ) :=
    hk₀.trans (by exact_mod_cast hk)
  have hk1 := (le_max_left _ _).trans hkR
  have hL : (k : ℝ) ≤ (k : ℝ) ^ 19 := by
    simpa only [pow_one] using pow_le_pow_right₀ hk1 (by decide : 1 ≤ (19 : ℕ))
  have hroot : 1 / c ≤ ((k : ℝ) ^ (19 : ℕ)) ^ (1 / 4 : ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (1 / c) ^ (4 : ℕ))
      ((le_max_right _ _).trans (hkR.trans hL)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 1 / c)] at hp
    norm_num at hp
    simpa only [one_div] using hp
  have hR := (hg t ht 1 ((k : ℝ) ^ (19 : ℕ)) le_rfl (hk1.trans hL)).2.2
  have hR₁ : 1 ≤ scaleR μ ((k : ℝ) ^ (19 : ℕ)) t := by
    calc
      1 = c * (1 / c) := by field_simp
      _ ≤ c * (((k : ℝ) ^ (19 : ℕ)) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hroot hc.le
      _ ≤ _ := hR
  unfold respShift scaleW
  apply Nat.le_floor
  rw [Nat.cast_one]
  simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hR₁ 2

end FPPCurvature
