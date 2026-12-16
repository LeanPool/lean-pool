/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondL1
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SameRoadIncrementFarAux

/-!
# Helpers for `transverseIncrement_centered`: approximating a variable by a local one

Let `W` be a measurable integrable variable on a world space and `T` a measurable variable with
`E |T - W| ≤ ε < ∞` (the near trip of the paper). Put `D = W - T`; then `T` is integrable and the
centered projection splits almost surely as `𝓒_R W = 𝓒_R T + 𝓒_R D`.

* `centered_sub_le_of_local`: if `T` is almost surely unchanged by resampling the inputs outside
`R`, then
  `𝓒_R T = T - E T` and `‖(W - E W) - 𝓒_R W‖₁ ≤ 4 ε`.
* `centered_le_of_zero`: if `𝓒_R T = 0` almost surely, then `‖𝓒_R W‖₁ ≤ 2 ε`.

Both use the `L¹` bound `E |𝓒_R D| ≤ 2 E |D|` of `centeredCond_L1` and the additivity of the
centered
projection (a helper of `sameRoad_increment_far`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.TransverseIncrementCenteredAux

variable {U : PrivateField} {Λ : Type}

/-- The difference `W - T` of a measurable variable and a measurable `L¹`-approximation of it is
integrable,
and `T` is integrable when `W` is. -/
theorem integrable_diff (P : Measure Config) (W T : World U Λ → ℝ)
    (hW : Measurable W) (hWi : Integrable W (worldLaw P U Λ)) (hT : Measurable T) {ε : ℝ≥0∞}
    (hε : ε ≠ ∞)
    (hWT : ∫⁻ x, ENNReal.ofReal |T x - W x| ∂(worldLaw P U Λ) ≤ ε) :
    Integrable (fun x => W x - T x) (worldLaw P U Λ) ∧ Integrable T (worldLaw P U Λ) := by
  have hD : Integrable (fun x => W x - T x) (worldLaw P U Λ) := by
    refine ⟨(hW.sub hT).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt hWT (lt_top_iff_ne_top.2 hε))
    refine lintegral_congr fun x => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
  refine ⟨hD, ?_⟩
  have h := hWi.sub hD
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp

/-- The `L¹` size of `D = W - T` is at most `ε`. -/
theorem lintegral_diff_le (P : Measure Config) (W T : World U Λ → ℝ) {ε :
ℝ≥0∞}
    (hWT : ∫⁻ x, ENNReal.ofReal |T x - W x| ∂(worldLaw P U Λ) ≤ ε) :
    ∫⁻ x, ENNReal.ofReal |(fun x => W x - T x) x| ∂(worldLaw P U Λ) ≤ ε := by
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hWT
  simp only [abs_sub_comm]

/-- If `𝓒_R T = 0` almost surely, then `‖𝓒_R W‖₁ ≤ 2 ε`. -/
theorem centered_le_of_zero (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (R : Set Plane)
    (W T : World U Λ → ℝ) (hW : Measurable W) (hWi : Integrable W (worldLaw P U Λ))
    (hT : Measurable T) {ε : ℝ≥0∞} (hε : ε ≠ ∞)
    (hWT : ∫⁻ x, ENNReal.ofReal |T x - W x| ∂(worldLaw P U Λ) ≤ ε)
    (hzero : ∀ᵐ x ∂(worldLaw P U Λ), centeredCond P R T x = 0) :
    ∫⁻ x, ENNReal.ofReal |centeredCond P R W x| ∂(worldLaw P U Λ) ≤ 2 * ε := by
  obtain ⟨hD, hTi⟩ := integrable_diff P W T hW hWi hT hε hWT
  have hadd := SameRoadIncrementFarAux.centeredCond_add_ae P F hPF U R T (fun x => W x - T x) hTi hD
  have hWeq : (fun w => T w + (W w - T w)) = W := by
    funext w
    ring
  rw [hWeq] at hadd
  calc ∫⁻ x, ENNReal.ofReal |centeredCond P R W x| ∂(worldLaw P U Λ)
      = ∫⁻ x, ENNReal.ofReal |centeredCond P R (fun x => W x - T x) x| ∂(worldLaw P U Λ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hadd, hzero] with x h1 h2
        rw [h1, h2, zero_add]
    _ ≤ 2 * ∫⁻ x, ENNReal.ofReal |(fun x => W x - T x) x| ∂(worldLaw P U Λ) :=
        centeredCond_L1 P F hPF U R _ (hW.sub hT)
    _ ≤ 2 * ε := by
        gcongr
        exact lintegral_diff_le P W T hWT

/-- If `T` is almost surely unchanged by resampling the inputs outside `R`, then
`‖(W - E W) - 𝓒_R W‖₁ ≤ 4 ε`. -/
theorem centered_sub_le_of_local (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (R : Set Plane)
    (W T : World U Λ → ℝ) (hW : Measurable W) (hWi : Integrable W (worldLaw P U Λ))
    (hT : Measurable T) {ε : ℝ≥0∞} (hε : ε ≠ ∞)
    (hWT : ∫⁻ x, ENNReal.ofReal |T x - W x| ∂(worldLaw P U Λ) ≤ ε)
    (hloc : ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), T (mergeWorld R x y) = T x) :
    ∫⁻ x, ENNReal.ofReal
        |W x - ∫ y, W y ∂(worldLaw P U Λ) - centeredCond P R W x| ∂(worldLaw P U Λ) ≤ 4 * ε := by
  have := isProbabilityMeasure_worldLaw P U Λ
  obtain ⟨hD, hTi⟩ := integrable_diff P W T hW hWi hT hε hWT
  have hadd := SameRoadIncrementFarAux.centeredCond_add_ae P F hPF U R T (fun x => W x - T x) hTi hD
  have hWeq : (fun w => T w + (W w - T w)) = W := by
    funext w
    ring
  rw [hWeq] at hadd
  -- `𝓒_R T = T - E T`
  have hCT : ∀ᵐ x ∂(worldLaw P U Λ), centeredCond P R T x = T x - ∫ y, T y ∂(worldLaw P U Λ) := by
    filter_upwards [hloc] with x hx
    unfold centeredCond condMean
    rw [integral_congr_ae hx]
    simp
  have hmean : ∫ y, W y ∂(worldLaw P U Λ) =
      ∫ y, T y ∂(worldLaw P U Λ) + ∫ y, (W y - T y) ∂(worldLaw P U Λ) := by
    rw [← integral_add hTi hD]
    simp
  set D : World U Λ → ℝ := fun x => W x - T x with hDdef
  have hpt : ∀ᵐ x ∂(worldLaw P U Λ),
      ENNReal.ofReal |W x - ∫ y, W y ∂(worldLaw P U Λ) - centeredCond P R W x| ≤
        (ENNReal.ofReal |D x| + ENNReal.ofReal |∫ y, D y ∂(worldLaw P U Λ)|) +
          ENNReal.ofReal |centeredCond P R D x| := by
    filter_upwards [hadd, hCT] with x h1 h2
    have hx : W x - ∫ y, W y ∂(worldLaw P U Λ) - centeredCond P R W x =
        D x - ∫ y, D y ∂(worldLaw P U Λ) - centeredCond P R D x := by
      rw [h1, h2, hmean]
      simp only [hDdef]
      ring
    rw [hx]
    calc ENNReal.ofReal |D x - ∫ y, D y ∂(worldLaw P U Λ) - centeredCond P R D x|
        ≤ ENNReal.ofReal (|D x| + |∫ y, D y ∂(worldLaw P U Λ)| + |centeredCond P R D x|) := by
          apply ENNReal.ofReal_le_ofReal
          calc _ ≤ |D x - ∫ y, D y ∂(worldLaw P U Λ)| + |centeredCond P R D x| := abs_sub _ _
            _ ≤ _ := by gcongr; exact abs_sub _ _
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  have hint : ENNReal.ofReal |∫ y, D y ∂(worldLaw P U Λ)| ≤ ε := by
    refine le_trans ?_ (lintegral_diff_le P W T hWT)
    have h := eNorm_integral_le_lintegral_eNorm (μ := worldLaw P U Λ) D
    simpa only [Real.eNorm_eq_ofReal_abs] using h
  have hDm : Measurable (fun x => ENNReal.ofReal |D x| + ENNReal.ofReal |∫ y, D y ∂(worldLaw P U
  Λ)|) :=
    ((continuous_abs.measurable.comp (hW.sub hT)).ennreal_ofReal).add measurable_const
  calc ∫⁻ x, ENNReal.ofReal
        |W x - ∫ y, W y ∂(worldLaw P U Λ) - centeredCond P R W x| ∂(worldLaw P U Λ)
      ≤ ∫⁻ x, ((ENNReal.ofReal |D x| + ENNReal.ofReal |∫ y, D y ∂(worldLaw P U Λ)|) +
          ENNReal.ofReal |centeredCond P R D x|) ∂(worldLaw P U Λ) := lintegral_mono_ae hpt
    _ = (∫⁻ x, ENNReal.ofReal |D x| ∂(worldLaw P U Λ) +
          ENNReal.ofReal |∫ y, D y ∂(worldLaw P U Λ)|) +
          ∫⁻ x, ENNReal.ofReal |centeredCond P R D x| ∂(worldLaw P U Λ) := by
        rw [lintegral_add_left hDm, lintegral_add_right _ measurable_const]
        simp
    _ ≤ (ε + ε) + 2 * ε := by
        gcongr
        · exact lintegral_diff_le P W T hWT
        · calc ∫⁻ x, ENNReal.ofReal |centeredCond P R D x| ∂(worldLaw P U Λ)
              ≤ 2 * ∫⁻ x, ENNReal.ofReal |D x| ∂(worldLaw P U Λ) :=
                centeredCond_L1 P F hPF U R D (hW.sub hT)
            _ ≤ 2 * ε := by gcongr; exact lintegral_diff_le P W T hWT
    _ = 4 * ε := by ring

end AhlbergHoffman.Strict.Improvement.TransverseIncrementCenteredAux
