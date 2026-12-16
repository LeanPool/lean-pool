/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GeometricCutoffSum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FirstSumMeanAux
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Helpers for `blockPrice_mean`: the averaging over the dyadic cutoffs

Source: Part V, Section 9.4. Generic and deterministic pieces of the assembly: the capped mean as
the average over the
cutoffs of the one-cutoff capped means, the dyadic sum of the tail probabilities
(`geometricCutoffSum`), and the
averaging of the per-cutoff inequalities.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockPriceMeanAux

/-- The mean of the capped cost is the average over the cutoffs of the one-cutoff means. -/
theorem integral_capWeight {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {Z : Ω → ℝ} (hZm : Measurable Z) {Q T : ℝ} (hQ : 0 ≤ Q) (hT : 0 ≤ T) (J : ℕ) :
    ∫ x, capWeight Q T J (Z x) ∂ν =
      (J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, ∫ x, capClip Q (2 ^ h * T) (Z x) ∂ν := by
  have hi : ∀ h ∈ Finset.range J, Integrable (fun x => capClip Q (2 ^ h * T) (Z x)) ν := by
    intro h _
    have hM : 0 ≤ 2 ^ h * T := by positivity
    refine Integrable.of_bound ((FirstSumMeanAux.measurable_capClip Q _).comp
      hZm).aestronglyMeasurable
      (2 ^ h * T + Q * (2 ^ h * T)) (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨hlo, hhi⟩ := capClip_mem_Icc hQ hM (Z x)
    have hQM := mul_nonneg hQ hM
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hlo, hM], by linarith only [hhi, hQM]⟩
  unfold capWeight
  rw [integral_const_mul, integral_finsetSum _ hi]

/-- The dyadic sum of the weighted tail probabilities is at most twice the mean absolute value
(`geometricCutoffSum`, Part V, Section 9.4). -/
theorem cutoff_prob_sum {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZi : Integrable Z ν) {T : ℝ} (hT : 0 < T) (J : ℕ) :
    ∑ h ∈ Finset.range J, (2 ^ h * T) * (ν {x | 2 ^ h * T < Z x}).toReal ≤
      2 * ∫ x, |Z x| ∂ν := by
  have hmeas : ∀ h : ℕ, MeasurableSet {x | 2 ^ h * T < Z x} := fun h =>
    measurableSet_lt measurable_const hZm
  have hii : ∀ h : ℕ, Integrable (fun x => (2 ^ h * T) *
      (if 2 ^ h * T < Z x then (1 : ℝ) else 0)) ν := by
    intro h
    refine (((integrable_const (1 : ℝ)).indicator (hmeas h)).const_mul (2 ^ h * T)).congr ?_
    filter_upwards [] with x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hind : ∀ h : ℕ, (2 ^ h * T) * (ν {x | 2 ^ h * T < Z x}).toReal =
      ∫ x, (2 ^ h * T) * (if 2 ^ h * T < Z x then (1 : ℝ) else 0) ∂ν := by
    intro h
    rw [integral_const_mul]
    congr 1
    calc (ν {x | 2 ^ h * T < Z x}).toReal
        = ∫ x, ({x | 2 ^ h * T < Z x} : Set Ω).indicator (fun _ => (1 : ℝ)) x ∂ν :=
          (integral_indicator_one (μ := ν) (hmeas h)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [Finset.sum_congr rfl fun h _ => hind h,
    ← integral_finsetSum _ fun h _ => hii h, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun h _ => hii h) (hZi.abs.const_mul 2) fun x => ?_
  exact (geometricCutoffSum (Z x) T hT J).trans
    (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (by norm_num))

/-- The lower integral bound `∫⁻ ofReal |Z| ≤ ofReal C` gives the Bochner bound `∫ |Z| ≤ C`. -/
theorem integral_abs_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {Z : Ω → ℝ} (hZm : Measurable Z) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ x, ENNReal.ofReal |Z x| ∂ν ≤ ENNReal.ofReal C) : ∫ x, |Z x| ∂ν ≤ C := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => abs_nonneg (Z x))
    (continuous_abs.measurable.comp hZm).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/-- Averaging the per-cutoff inequalities over `h < J`. -/
theorem average_cutoffs {J : ℕ} (hJ : 1 ≤ J) {Avg b Cb K : ℝ} {A S : ℕ → ℝ}
    (h : ∀ h ∈ Finset.range J, Avg ≤ b * A h + Cb + K * S h) :
    Avg ≤ b * ((J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, A h) + Cb +
      K * ((J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, S h) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hs := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hs
  calc Avg = (J : ℝ)⁻¹ * (J * Avg) := by field_simp
    _ ≤ (J : ℝ)⁻¹ * (b * ∑ h ∈ Finset.range J, A h + J * Cb + K * ∑ h ∈ Finset.range J, S h) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hJ'.le)
    _ = _ := by field_simp

/-- Interchange of the phase average and the cutoff average. -/
theorem avg_swap (q J : ℕ) (I : ℕ → ℕ → ℝ) :
    (1 / (q : ℝ)) * ∑ a ∈ Finset.range q, ((J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, I a h) =
      (J : ℝ)⁻¹ * ∑ h ∈ Finset.range J, ((1 / (q : ℝ)) * ∑ a ∈ Finset.range q, I a h) := by
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- The weighted tail probabilities, summed over the cutoffs and averaged over the phases. -/
theorem sum_tail_le {q J : ℕ} (hq : 0 < q) (I : Finset ℤ) (M : ℕ → ℝ) (p : ℕ → ℤ → ℕ → ℝ) {C : ℝ}
    (h : ∀ a ∈ Finset.range q, ∀ i ∈ I, ∑ k ∈ Finset.range J, M k * p a i k ≤ C) :
    ∑ k ∈ Finset.range J, (M k * ∑ i ∈ I, ((1 / (q : ℝ)) * ∑ a ∈ Finset.range q, p a i k)) ≤
      I.card * C := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e : ∑ k ∈ Finset.range J, (M k * ∑ i ∈ I, ((1 / (q : ℝ)) * ∑ a ∈ Finset.range q, p a i k)) =
      ∑ i ∈ I, ((1 / (q : ℝ)) * ∑ a ∈ Finset.range q, ∑ k ∈ Finset.range J, M k * p a i k) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e]
  calc _ ≤ ∑ i ∈ I, ((1 / (q : ℝ)) * ∑ a ∈ Finset.range q, C) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a ha => h a ha i hi) (by positivity)
    _ = I.card * C := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
        field_simp

/-- The final arithmetic: dividing by the block length. -/
theorem assemble {Avg b X R Cb T Jr K S c Q C₀ : ℝ} (hb : 0 < b) (hT : 0 < T) (hJ : 0 < Jr)
    (hQ : 0 ≤ Q) (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hK : K = 1 + c * Q) (hX : X ≤ R)
    (hAvg : Avg ≤ b * X + Cb / T + K * (Jr⁻¹ * S)) (hS : S ≤ c * (2 * C₀)) :
    b⁻¹ * Avg ≤ R + Cb / b / T + (1 + c) * (2 * C₀ * c) / b * (1 + Q) / Jr := by
  have hKnn : 0 ≤ K := by rw [hK]; positivity
  have hKle : K ≤ (1 + c) * (1 + Q) := by rw [hK]; nlinarith [mul_nonneg hc hQ]
  have hKS : K * S ≤ (1 + c) * (1 + Q) * (c * (2 * C₀)) :=
    (mul_le_mul_of_nonneg_left hS hKnn).trans
      (mul_le_mul_of_nonneg_right hKle (by positivity))
  calc b⁻¹ * Avg ≤ b⁻¹ * (b * X + Cb / T + K * (Jr⁻¹ * S)) :=
        mul_le_mul_of_nonneg_left hAvg (inv_nonneg.2 hb.le)
    _ = X + Cb / b / T + (K * S) / (b * Jr) := by field_simp
    _ ≤ R + Cb / b / T + ((1 + c) * (1 + Q) * (c * (2 * C₀))) / (b * Jr) := by
        gcongr
    _ = _ := by field_simp

end AhlbergHoffman.Strict.Improvement.BlockPriceMeanAux
