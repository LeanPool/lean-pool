/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoLocalTranslation
public import LeanPool.C187.C187KatoMollifierContraction
public import LeanPool.C187.C187KatoGaussianLocalLimit

/-! Probability mollifiers concentrated near zero converge in local L¹
and in every fixed Gaussian L¹ pairing of the rough Kato data. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace C187.PassB

theorem tendsto_local_L1_probabilityTranslateAverage
    {ι : Type*} {l : Filter ι} (ν : ι → Measure KatoPlane)
    [∀ i, IsProbabilityMeasure (ν i)]
    {w : KatoPlane → ℝ} (hw : Measurable w) (hLocal : LocallyIntegrable w volume)
    (hInt : ∀ i x, Integrable (fun a => w (x - a)) (ν i))
    (hSupp : ∀ r > (0 : ℝ), ∀ᶠ i in l, ∀ᵐ a ∂ν i, a ∈ ball (0 : KatoPlane) r)
    (R : ℝ) :
    Tendsto (fun i => ∫⁻ x in closedBall (0 : KatoPlane) R,
      ENNReal.ofReal |probabilityTranslateAverage (ν i) w x - w x|) l (𝓝 0) := by
  let K := closedBall (0 : KatoPlane) R
  let d (x a : KatoPlane) := ENNReal.ofReal |w (x - a) - w x|
  have hM : Measurable (Function.uncurry d) := by
    unfold Function.uncurry d
    fun_prop
  have hAt0 : Tendsto (fun a => ∫⁻ x in K, d x a) (𝓝 0) (𝓝 0) :=
    tendsto_lintegral_local_translation hw hLocal R
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hE := ENNReal.tendsto_nhds_zero.mp hAt0 ε hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hE
  filter_upwards [hSupp r hr] with i hi
  have hJ (x : KatoPlane) : ENNReal.ofReal |probabilityTranslateAverage (ν i) w x - w x| ≤
      ∫⁻ a, d x a ∂ν i := by
    have hEq : probabilityTranslateAverage (ν i) w x - w x =
        ∫ a, w (x - a) - w x ∂ν i := by
      rw [integral_sub (hInt i x) (integrable_const _), integral_const]
      simp [probabilityTranslateAverage]
    rw [hEq, ← Real.eNorm_eq_ofReal_abs]
    simpa only [d, Real.eNorm_eq_ofReal_abs] using
      (eNorm_integral_le_lintegral_eNorm (μ := ν i) (fun a => w (x - a) - w x))
  calc
    _ ≤ ∫⁻ x in K, ∫⁻ a, d x a ∂ν i := lintegral_mono hJ
    _ = ∫⁻ a, (∫⁻ x in K, d x a) ∂ν i := lintegral_lintegral_swap hM.aemeasurable
    _ ≤ ∫⁻ _, ε ∂ν i := lintegral_mono_ae (hi.mono fun _ ha => hball ha)
    _ = ε := by simp

theorem tendsto_pairHeatAverage_probabilityTranslate_diff
    {ι : Type*} {l : Filter ι} (ν : ι → Measure KatoPlane) [∀ i, IsProbabilityMeasure (ν i)]
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hInt : ∀ i x, Integrable (fun a => w (x - a)) (ν i))
    (hSupp : ∀ r > (0 : ℝ), ∀ᶠ i in l, ∀ᵐ a ∂ν i, a ∈ ball (0 : KatoPlane) r)
    {S : ℝ} (hS : 0 < S) :
    Tendsto (fun i => pairHeatAverage (fun x => probabilityTranslateAverage (ν i) w x - w x) S 0)
      l (𝓝 0) := by
  have hLocal := (locallyIntegrable_and_uniformUnitMass_of_planarKato hw hKato).1
  let d (i : ι) (x : KatoPlane) := probabilityTranslateAverage (ν i) w x - w x
  have hd (i : ι) : Measurable (d i) :=
    (measurable_probabilityTranslateAverage (ν i) hw).sub hw
  have htwo : 0 < 2*S := by positivity
  obtain ⟨B, hB, hHeat⟩ := uniform_pairHeatAverage_at_positive_times hw hKato htwo
  have hHeatAt := hHeat (2*S) le_rfl
  have hM (i : ι) (x : KatoPlane) : pairHeatAverage (probabilityTranslateAverage (ν i) w)
      (2*S) x ≤ B := by
    calc
      _ ≤ ∫⁻ a, pairHeatAverage w (2*S) (x - a) ∂ν i :=
        pairHeatAverage_probabilityTranslate_le (ν i) hw _ _
      _ ≤ ∫⁻ _, B ∂ν i := lintegral_mono (fun a => hHeatAt (x - a))
      _ = B := by simp
  have hWide (i : ι) : pairHeatAverage (d i) (2*S) 0 ≤ B+B := by
    let G (x : KatoPlane) := relativeHeat (2*S) (-x)
    have h1 : Measurable (fun x => G x * ENNReal.ofReal |probabilityTranslateAverage (ν i) w
        x|) := by
      have hf := measurable_probabilityTranslateAverage (ν i) hw
      unfold G relativeHeat
      fun_prop
    simp only [pairHeatAverage, zero_sub] at hM hHeatAt ⊢
    calc
      _ ≤ ∫⁻ x, G x * ENNReal.ofReal |probabilityTranslateAverage (ν i) w x| +
          G x * ENNReal.ofReal |w x| := by
        refine lintegral_mono (fun x => ?_)
        rw [← mul_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (abs_sub _ _)) _
      _ = (∫⁻ x, G x * ENNReal.ofReal |probabilityTranslateAverage (ν i) w x|) +
          (∫⁻ x, G x * ENNReal.ofReal |w x|) := lintegral_add_left h1 _
      _ ≤ B+B := add_le_add (by simpa only [pairHeatAverage, zero_sub, G] using hM i 0)
        (by simpa only [pairHeatAverage, zero_sub, G] using hHeatAt 0)
  exact tendsto_pairHeatAverage_of_local_L1_and_wide_bound d hd hS (B+B)
    (ENNReal.add_lt_top.mpr ⟨hB,hB⟩) hWide
    (tendsto_local_L1_probabilityTranslateAverage ν hw hLocal hInt hSupp)

end C187.PassB
