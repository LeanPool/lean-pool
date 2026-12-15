/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Profile
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Window tails and rounding moments for the normalized ordinary profile. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance FPPLattice
open scoped NNReal ENNReal

namespace FPPCurvature

theorem bm_profile_data_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c A θ C : ℝ, 0 < c ∧ 0 < A ∧ 0 < θ ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → 1 ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      ∀ m : ℕ, 2 ≤ m * k ^ 19 →
      let Q := scaleR μ ((k : ℝ) ^ 20) t
      let W := scaleW μ ((k : ℝ) ^ 20) t
      let B := profileProcess μ k m t x
      (∀ i, Integrable (fun ω => B ω i) P) ∧
      (∀ w v : ℝ, 1 ≤ w → 1 ≤ v →
        P {ω | ∃ i : ℤ, |(i : ℝ)| ≤ w * W ∧ v * Real.sqrt w < |B ω i|} ≤
          ENNReal.ofReal (A * Real.exp (-(c * v ^ θ)))) ∧
      (∀ (I : Type) [Finite I] [Nonempty I] (u y : I → ℤ) (T d : ℝ), 0 < T → 0 < d →
        (∀ i, |(u i : ℝ)| ≤ T) → (∀ i, |(y i : ℝ)| ≤ T) →
        (∀ i, |(u i : ℝ) - y i| ≤ d) →
        ∃ D : Config 1 → ℝ, Integrable D P ∧ (∀ ω i, |B ω (u i) - B ω (y i)| ≤ D ω) ∧
          ∫ ω, D ω ∂P ≤ C * (2 * T) ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) / Q) := by
  obtain ⟨c, A, θ, hc, hA, hθ, hholder⟩ := bm_exit_holder_of_useful F hU P hP μ hμ
  obtain ⟨C, hC, hmoment⟩ := bm_profile_rounding_moment hc hA hθ
  obtain ⟨_, _, _, _, k₀, htilt⟩ := respTilt_slope_scales_of_useful F hU P hP μ hμ
  let c' := c * (1 / 2 : ℝ) ^ θ
  let A' := max A (Real.exp c)
  refine ⟨c', A', θ, C, by dsimp [c']; positivity,
    hA.trans_le (le_max_left _ _), hθ, hC, k₀, ?_⟩
  intro k hk hk₁ t ht x hx m hm
  obtain ⟨s, hs, _, _, hst, _, _⟩ := htilt k hk t ht x hx
  let Q := scaleR μ ((k : ℝ) ^ 20) t
  let W := scaleW μ ((k : ℝ) ^ 20) t
  let B := profileProcess μ k m t x
  let f (ω : Config 1) (i : ℤ) := (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ)
    (respTilt μ k t x) i ω).toReal
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ (by positivity) t).1
  have hW : W = Q ^ 2 := rfl
  have hf (i : ℤ) : Measurable (fun ω => f ω i) := by
    unfold f
    simp_rw [corLinearExit_eq_regFlat_add μ s _ (m * k ^ 19) (by omega)]
    exact ((regFlat_measurable μ s _ 0 _ i).add_const _).ereal_toReal
  have htRaw (a w : ℝ) (hw : 0 < w) (v : ℝ) (hv : 1 ≤ v) :=
    hholder s hst (m * k ^ 19) hm a w hw v hv
  simp only [hs] at htRaw
  have hround (I : Type) [Finite I] [Nonempty I] (u y : I → ℤ)
      (T d : ℝ) (hT : 0 < T) (hd : 0 < d)
      (hu : ∀ i, |(u i : ℝ)| ≤ T) (hy : ∀ i, |(y i : ℝ)| ≤ T) (huy : ∀ i, |(u i : ℝ) - y i| ≤ d) :
      ∃ D : Config 1 → ℝ, Integrable D P ∧ (∀ ω i, |B ω (u i) - B ω (y i)| ≤ D ω) ∧
        ∫ ω, D ω ∂P ≤ C * (2 * T) ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) / Q := by
    have hends : -T + 2 * T = T := by ring
    obtain ⟨D, hD, hbound, hInt⟩ := hmoment P f hf I u y (a := -T) (w := 2 * T)
      (d := d) (by positivity) hd
      (fun i => by rw [hends]; exact abs_le.mp (hu i))
      (fun i => by rw [hends]; exact abs_le.mp (hy i)) huy (htRaw _ _ (by positivity))
    refine ⟨fun ω => D ω / Q, hD.div_const _, ?_, ?_⟩
    · intro ω i
      change |(f ω (u i) - f ω 0) / Q - (f ω (y i) - f ω 0) / Q| ≤ D ω / Q
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hQ]
      exact div_le_div_of_nonneg_right (hbound ω i) hQ.le
    · rw [integral_div]
      exact div_le_div_of_nonneg_right hInt hQ.le
  change (∀ i, Integrable (fun ω => B ω i) P) ∧ _ ∧ _
  refine ⟨?_, ?_, hround⟩
  · intro i
    let T := 1 + |(i : ℝ)|
    obtain ⟨D, hD, hbound, _⟩ := hround Unit (fun _ => i) (fun _ => 0) T T
      (by dsimp [T]; positivity) (by dsimp [T]; positivity)
      (fun _ => by dsimp [T]; linarith) (fun _ => by
        simp only [Int.cast_zero, abs_zero, T]
        positivity)
      (fun _ => by simp only [Int.cast_zero, sub_zero, T]; linarith)
    exact hD.mono' (bm_measurable_profileProcess μ k m t x (by omega) i).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        simpa only [Real.norm_eq_abs, show B ω 0 = 0 by simp [B, profileProcess], sub_zero]
          using hbound ω ())
  · intro w z hw hz
    by_cases hz₂ : 2 ≤ z
    · have hT : 0 < w * W := by rw [hW]; positivity
      refine (measure_mono ?_).trans ((htRaw (-(w * W)) (2 * (w * W)) (by positivity)
        (z / 2) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro ω ⟨i, hi, hω⟩
        have hω' : z * Real.sqrt w * Q < |f ω i - f ω 0| := by
          change z * Real.sqrt w < |(f ω i - f ω 0) / Q| at hω
          rwa [abs_div, abs_of_pos hQ, lt_div_iff₀ hQ] at hω
        have hend : -(w * W) + 2 * (w * W) = w * W := by ring
        refine ⟨i, 0, by rw [hend]; exact abs_le.mp hi, by rw [hend]; simp; linarith, ?_⟩
        refine lt_of_le_of_lt ?_ hω'
        simp only [Int.cast_zero, sub_zero]
        have h₂ : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (by norm_num : (1 / 4 : ℝ) ≤ 1)
        have hpow : (w * W) ^ (1 / 4 : ℝ) * (w * W) ^ (1 / 4 : ℝ) = Real.sqrt w * Q := by
          rw [← Real.rpow_add hT, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
            ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : 0 ≤ w), hW, Real.sqrt_sq hQ.le]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT.le]
        calc
          _ ≤ (z / 2 * 2) * ((w * W) ^ (1 / 4 : ℝ) * (w * W) ^ (1 / 4 : ℝ)) := by
            simp only [mul_assoc (z / 2)]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← mul_assoc]
            exact (mul_le_mul (mul_le_mul_of_nonneg_right h₂ (by positivity))
              (Real.rpow_le_rpow (abs_nonneg _) hi (by norm_num)) (by positivity) (by
                positivity)).trans_eq
                (by ring)
          _ = _ := by rw [hpow]; ring
      · rw [show z / 2 = (1 / 2 : ℝ) * z by ring, Real.mul_rpow (by norm_num) (by positivity)]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    · calc
        _ ≤ P univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc
            1 ≤ Real.exp c * Real.exp (-(c' * z ^ θ)) := by
              rw [← Real.exp_add, ← Real.exp_zero]
              apply Real.exp_le_exp.mpr
              have hh := Real.rpow_le_one (by positivity : 0 ≤ (1 / 2 : ℝ) * z)
                (by linarith : (1 / 2 : ℝ) * z ≤ 1) hθ.le
              rw [Real.mul_rpow (by norm_num) (by positivity)] at hh
              dsimp [c']
              linarith only [mul_le_mul_of_nonneg_left hh hc.le]
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

end FPPCurvature
