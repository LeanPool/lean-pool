/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Moments.Variance

/-! # Variance estimates by independent bounded approximations -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace FPPFluctuations.Final

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Clipping to the symmetric interval of radius `H`. -/
def flatClip (H x : ℝ) : ℝ := max (-H) (min H x)

theorem measurable_flatClip (H : ℝ) : Measurable (flatClip H) :=
  measurable_const.max (measurable_const.min measurable_id)

theorem flatClip_abs_le {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : |flatClip H x| ≤ H :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem flatClip_sq_error {H : ℝ} (hH : 0 < H) (x : ℝ) :
    (x - flatClip H x) ^ 2 ≤ x ^ 4 / H ^ 2 := by
  by_cases h : |x| ≤ H
  · obtain ⟨hl, hh⟩ := abs_le.mp h
    rw [flatClip, min_eq_right hh, max_eq_right hl, sub_self]
    simpa only [zero_pow two_ne_zero] using (show 0 ≤ x ^ 4 / H ^ 2 by positivity)
  have hh : H ≤ |x| := (lt_of_not_ge h).le
  have hsq : H ^ 2 ≤ x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hH.le hh 2
  have herr : (x - flatClip H x) ^ 2 ≤ x ^ 2 := by
    unfold flatClip
    by_cases h₁ : H ≤ x
    · rw [min_eq_left h₁, max_eq_right (by linarith)]
      nlinarith only [mul_nonneg hH.le (sub_nonneg.mpr h₁)]
    · have h₂ : x < -H := by
        by_contra! h₂
        exact h (abs_le.mpr ⟨h₂, le_of_not_ge h₁⟩)
      rw [min_eq_right (by linarith), max_eq_left h₂.le]
      nlinarith only [mul_nonneg hH.le (sub_nonneg.mpr h₂.le)]
  calc
    (x - flatClip H x) ^ 2 ≤ x ^ 2 := herr
    _ ≤ x ^ 4 / H ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hH)).mpr
      calc
        x ^ 2 * H ^ 2 ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = x ^ 4 := by ring

/-- A bounded local version that agrees off an outer-measurable failure set gives a square error
controlled by the fourth moment and the outer probability of failure. -/
theorem integral_sq_sub_flatClip_le {f V : Ω → ℝ} {S : Set Ω} {H p : ℝ}
    (hH : 0 < H) (hp : 0 ≤ p) (hV : AEMeasurable V μ)
    (hf : MemLp f 2 μ) (hf₄ : Integrable (fun ω => f ω ^ 4) μ)
    (hgood : ∀ᵐ ω ∂μ, ω ∉ S → V ω = f ω) (hbad : μ S ≤ ENNReal.ofReal p) :
    (∫ ω, (f ω - flatClip H (V ω)) ^ 2 ∂μ) ≤
      2 * ((∫ ω, f ω ^ 4 ∂μ) / H ^ 2) + 8 * H ^ 2 * p := by
  let T := toMeasurable μ S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTp : μ.real T ≤ p := by
    rw [measureReal_def, show μ T = μ S from measure_toMeasurable _]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq (ENNReal.toReal_ofReal hp)
  let c := 8 * H ^ 2
  have hc : 0 ≤ c := by positivity
  let D := fun ω => 2 * (f ω ^ 4 / H ^ 2)
  have hD : Integrable D μ := (hf₄.div_const _).const_mul _
  have hI : Integrable (T.indicator fun _ : Ω => c) μ := (integrable_const c).indicator hT
  have hB : MemLp (fun ω => flatClip H (V ω)) 2 μ :=
    (memLp_top_of_bound ((measurable_flatClip H).comp_aemeasurable hV).aestronglyMeasurable H
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact flatClip_abs_le hH.le _)
    ).mono_exponent (by simp)
  have hle : (∫ ω, (f ω - flatClip H (V ω)) ^ 2 ∂μ) ≤
      ∫ ω, D ω + T.indicator (fun _ : Ω => c) ω ∂μ := by
    refine integral_mono_ae (hf.sub hB).integrable_sq (hD.add hI) ?_
    filter_upwards [hgood] with ω hω
    have htr := flatClip_sq_error hH (f ω)
    by_cases hmem : ω ∈ T
    · have hd : |flatClip H (f ω) - flatClip H (V ω)| ≤ 2 * H := by
        exact (abs_sub _ _).trans (by
          linarith only [flatClip_abs_le hH.le (f ω), flatClip_abs_le hH.le (V ω)])
      have hd' : (flatClip H (f ω) - flatClip H (V ω)) ^ 2 ≤ (2 * H) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
      have hsum : (f ω - flatClip H (V ω)) ^ 2 ≤
          2 * (f ω - flatClip H (f ω)) ^ 2 +
            2 * (flatClip H (f ω) - flatClip H (V ω)) ^ 2 := by
        nlinarith only [sq_nonneg (f ω - 2 * flatClip H (f ω) + flatClip H (V ω))]
      dsimp [D]
      rw [indicator_of_mem hmem]
      dsimp [c]
      linarith only [hsum, htr, hd']
    · rw [hω (fun hs => hmem (subset_toMeasurable μ S hs)), indicator_of_notMem hmem]
      dsimp [D]
      have hn : 0 ≤ f ω ^ 4 / H ^ 2 := div_nonneg (by positivity) (sq_nonneg _)
      linarith only [htr, hn]
  apply hle.trans
  rw [integral_add hD hI, integral_indicator_const c hT]
  change (∫ ω, 2 * (f ω ^ 4 / H ^ 2) ∂μ) + μ.real T * c ≤ _
  rw [integral_const_mul, integral_div]
  simpa only [c, mul_comm (μ.real T)] using add_le_add_right (mul_le_mul_of_nonneg_left hTp hc) _

/-- An independent approximation to a pair gives a bound in terms of its two square errors and the
original squared increment. -/
theorem variance_le_of_indepFun_approx {f g U V : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (hind : IndepFun U V μ) :
    variance f μ ≤ 8 * (∫ ω, (f ω - U ω) ^ 2 ∂μ) +
      6 * (∫ ω, (g ω - V ω) ^ 2 ∂μ) + 6 * (∫ ω, (f ω - g ω) ^ 2 ∂μ) := by
  have hfv : variance f μ ≤ 2 * variance U μ + 2 * variance (f - U) μ := by
    rw [variance_eq_integral hf.aemeasurable, variance_eq_integral hU.aemeasurable,
      variance_eq_integral (hf.sub hU).aemeasurable]
    let f₀ := fun ω => f ω - ∫ ξ, f ξ ∂μ
    let u₀ := fun ω => U ω - ∫ ξ, U ξ ∂μ
    let d₀ := fun ω => (f - U) ω - ∫ ξ, (f - U) ξ ∂μ
    have hu₂ : Integrable (fun ω => u₀ ω ^ 2) μ := (hU.sub (memLp_const _)).integrable_sq
    have hd₂ : Integrable (fun ω => d₀ ω ^ 2) μ := ((hf.sub hU).sub (memLp_const _)).integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hu₂.const_mul _) (hd₂.const_mul
    _)]
    refine integral_mono ((hf.sub (memLp_const _)).integrable_sq)
      ((hu₂.const_mul _).add (hd₂.const_mul _)) fun ω => ?_
    change f₀ ω ^ 2 ≤ 2 * u₀ ω ^ 2 + 2 * d₀ ω ^ 2
    have he : f₀ ω = u₀ ω + d₀ ω := by
      dsimp [f₀, u₀, d₀]
      rw [integral_sub (hf.integrable one_le_two) (hU.integrable one_le_two)]
      ring
    rw [he]
    nlinarith only [sq_nonneg (u₀ ω - d₀ ω)]
  have hUv : variance U μ ≤ variance (U - V) μ := by
    rw [variance_sub hU hV, hind.covariance_eq_zero hU hV]
    linarith only [variance_nonneg V μ]
  have hU₂ := (hU.sub hV).integrable_sq
  have hfu : Integrable (fun ω => (f ω - U ω) ^ 2) μ := (hf.sub hU).integrable_sq
  have hgv : Integrable (fun ω => (g ω - V ω) ^ 2) μ := (hg.sub hV).integrable_sq
  have hfg : Integrable (fun ω => (f ω - g ω) ^ 2) μ := (hf.sub hg).integrable_sq
  have he : (∫ ω, (U ω - V ω) ^ 2 ∂μ) ≤
      3 * ((∫ ω, (f ω - U ω) ^ 2 ∂μ) + (∫ ω, (g ω - V ω) ^ 2 ∂μ) +
        (∫ ω, (f ω - g ω) ^ 2 ∂μ)) := by
    calc
      (∫ ω, (U ω - V ω) ^ 2 ∂μ) ≤
          ∫ ω, 3 * (((f ω - U ω) ^ 2 + (g ω - V ω) ^ 2) + (f ω - g ω) ^ 2) ∂μ := by
        refine integral_mono hU₂ (((hfu.add hgv).add hfg).const_mul _) fun ω => ?_
        nlinarith only [sq_nonneg (U ω - V ω + 3 * (f ω - U ω)),
          sq_nonneg (U ω - V ω - 3 * (g ω - V ω)),
          sq_nonneg (U ω - V ω - 3 * (f ω - g ω))]
      _ = _ := by
        have hadd : Integrable (fun ω => (f ω - U ω) ^ 2 + (g ω - V ω) ^ 2) μ := hfu.add hgv
        rw [integral_const_mul, integral_add hadd hfg, integral_add hfu hgv]
  have hfue := variance_le_expectation_sq (hf.sub hU).aestronglyMeasurable
  have hUve := variance_le_expectation_sq (hU.sub hV).aestronglyMeasurable
  change variance (f - U) μ ≤ (∫ ω, (f ω - U ω) ^ 2 ∂μ) at hfue
  change variance (U - V) μ ≤ (∫ ω, (U ω - V ω) ^ 2 ∂μ) at hUve
  linarith only [hfv, hUv, hUve, hfue, he]

end FPPFluctuations.Final
