/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeObservedFirstDirectional
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Positivity

/-! # The real observed score density belongs to the native physical target -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'}

/-- At each physical graph parameter in the signed B5 neighborhood, the real
conditional integral used by the first root derivative is an actual observed
density of the native target. The observation and harmonic reference kernel
are unchanged. Equality of measures, not a new target law. -/
theorem native_graph_observed_law_with_real_conditional_density [DecidableEq ι]
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T a k u : ℝ}
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G a k) (fun _ ↦ u) 0 T)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (hnear : stiffnessShiftSize (harmonicGraphMatrix G α κ) (harmonicGraphMatrix G a k) < α / 4)
    {H : ℝ≥0} (hH : 0 < H) :
    let μ := P.map (path.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let η := condDistrib id obs μ
    let R := mixedFullStatePathDensityReal H.coe_nonneg (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G a k) T u
    (P'.map (target.stateSegment H)).map obs =
      (μ.map obs).withDensity (fun y ↦ ENNReal.ofReal (∫ p, R p ∂η y)) := by
  let μ := P.map (path.stateSegment H)
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let η := condDistrib id obs μ
  let ν := μ.map obs
  let K₀ := harmonicGraphMatrix G α κ
  let K := harmonicGraphMatrix G a k
  let R := mixedFullStatePathDensityReal H.coe_nonneg K₀ K T u
  let L (y : C(Horizon H, ℝ)) := ∫⁻ p, ENNReal.ofReal (R p) ∂η y
  let ν' := (P'.map (target.stateSegment H)).map obs
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let : IsFiniteMeasure (P'.map (target.stateSegment H)) := Measure.isFiniteMeasure_map P' _
  let : IsFiniteMeasure ν' := Measure.isFiniteMeasure_map (P'.map (target.stateSegment H)) _
  have hR : Measurable R :=
    ((Real.continuous_exp.comp (continuous_mixedFullAction H.coe_nonneg K₀ K T u)).const_mul
      (gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T)).measurable
  have hz (g : ι → ℝ) (A : ι → ι → ℝ) : 0 ≤ gibbsNormalizer g 0 A T :=
    integral_nonneg (fun _ ↦ Real.exp_nonneg _)
  have hRpos (p : StatePath ι H) : 0 ≤ R p :=
    mul_nonneg (div_nonneg (hz 0 K₀) (hz (fun _ ↦ u) K)) (Real.exp_nonneg _)
  have hLaw : ν' = ν.withDensity L := by
    refine (native_mixed_graph_observed_likelihood G path target hα hκ hu hT hnear hH).trans ?_
    apply withDensity_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    change (∫⁻ p, mixedFullStatePathDensity H.coe_nonneg K₀ K T u p ∂η y) =
      ∫⁻ p, ENNReal.ofReal (R p) ∂η y
    exact lintegral_congr fun p ↦ (ofReal_mixedFullStatePathDensityReal H.coe_nonneg K₀ K T
      u p).symm
  have hLint : (∫⁻ y, L y ∂ν) ≠ ∞ := by
    have h := congrArg (fun m : Measure C(Horizon H, ℝ) ↦ m univ) hLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← h]
    exact measure_ne_top ν' _
  have hLm : Measurable L := (ENNReal.measurable_ofReal.comp hR).lintegral_kernel
  have hAf : ∀ᵐ y ∂ν, L y < ∞ := ae_lt_top hLm hLint
  change ν' = ν.withDensity (fun y ↦ ENNReal.ofReal (∫ p, R p ∂η y))
  rw [hLaw]
  apply withDensity_congr_ae
  filter_upwards [hAf] with y hy
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hRpos)
    hR.aestronglyMeasurable]
  exact (ENNReal.ofReal_toReal hy.ne).symm

end C173.Call47
