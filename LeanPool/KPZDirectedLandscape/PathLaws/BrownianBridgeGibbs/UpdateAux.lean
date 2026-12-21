/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Measurable sampling and positive bounded changes of density for path updates. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PathLaws.BrownianBridgeGibbs

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]

/-- Sampling a jointly measurable function of data and a reference random variable
defines a kernel, as in the affine bridge construction.
Source: KM-OUTLINE-INT, §2. -/
noncomputable def sampleKernel (μ : ProbabilityMeasure X) (F : A → X → Y)
    (hF : Measurable (Function.uncurry F)) : Kernel A Y where
  toFun a := (μ : Measure X).map (F a)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.map_apply hF.of_uncurry_left hs]
    exact Kernel.measurable_kernel_prodMk_left (κ := Kernel.const A (μ : Measure X))
      (hF hs)

/-- The update kernel is a probability kernel.
Source: KM-OUTLINE-INT, §2. -/
instance isMarkovKernel_sampleKernel (μ : ProbabilityMeasure X) (F : A → X → Y)
    (hF : Measurable (Function.uncurry F)) : IsMarkovKernel (sampleKernel μ F hF) :=
  ⟨fun a => by
    change IsProbabilityMeasure ((μ : Measure X).map (F a))
    infer_instance⟩

/-- The sampling kernel is exactly the pushforward of the reference law
by the sample map, as in the affine bridge construction.
Source: KM-OUTLINE-INT, §2. -/
theorem sampleKernel_apply (μ : ProbabilityMeasure X) (F : A → X → Y)
    (hF : Measurable (Function.uncurry F)) (a : A) :
    sampleKernel μ F hF a = (μ : Measure X).map (F a) := rfl

section ContinuousSampling

variable [TopologicalSpace A] [FirstCountableTopology A]
  [TopologicalSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [BorelSpace Y]

omit [MeasurableSpace A] in
/-- A continuous sample map gives a weakly continuous family of probability
laws; bounded continuous tests and dominated convergence prove this fact.
Source: KM-OUTLINE-INT, §2. -/
theorem continuous_probabilityMeasure_map (μ : ProbabilityMeasure X) (F : A → X → Y)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun a => μ.map (F a)) := by
  -- Test weak continuity against a bounded continuous real function.
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  have hm (a : A) : Continuous (F a) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have heq (a : A) :
      (∫ y, g y ∂(μ.map (F a) : Measure Y)) = ∫ x, g (F a x) ∂(μ : Measure X) :=
    integral_map (hm a).measurable.aemeasurable g.continuous.aestronglyMeasurable
  simp_rw [heq]
  -- The common bound of the test function is integrable under a probability law.
  apply continuous_of_dominated (bound := fun _ => ‖g‖)
  · intro a
    exact (g.continuous.comp (hm a)).aestronglyMeasurable
  · intro a
    exact Filter.Eventually.of_forall fun x => g.norm_coe_le_norm (F a x)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun x =>
      g.continuous.comp (hF.comp (continuous_id.prodMk continuous_const))

end ContinuousSampling

section Tilt

variable (κ : Kernel A X) [IsMarkovKernel κ]
  (f : A → X → ℝ≥0) (hf : Measurable (Function.uncurry f))
  (hpos : ∀ a x, 0 < f a x) (C : ℝ≥0) (hbound : ∀ a x, f a x ≤ C)

include hf hpos C hbound in
/-- A strictly positive bounded weight has positive finite mass under each
reference probability law; this is the normalization step in a tilted update.
Source: KM-OUTLINE-INT, §2. -/
theorem tilt_mass_pos_finite (a : A) :
    0 < ∫⁻ x, (f a x : ℝ≥0∞) ∂κ a ∧
      (∫⁻ x, (f a x : ℝ≥0∞) ∂κ a) < ∞ := by
  -- Positivity holds on the whole support of a probability measure.
  have hs : Function.support (fun x => (f a x : ℝ≥0∞)) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ENNReal.coe_ne_zero.mpr (hpos a x).ne'
  constructor
  · rw [lintegral_pos_iff_support hf.of_uncurry_left.coe_nnreal_ennreal, hs,
      measure_univ]
    exact zero_lt_one
  · exact IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal (κ a)
      ⟨C, fun x => ENNReal.coe_le_coe.mpr (hbound a x)⟩

/-- The positive finite mass of a bounded weight, as used to normalize a
tilted update. The subtype records the domain of division.
Source: KM-OUTLINE-INT, §2. -/
noncomputable def tiltMass (a : A) : {z : ℝ≥0∞ // 0 < z ∧ z < ∞} :=
  ⟨∫⁻ x, (f a x : ℝ≥0∞) ∂κ a, tilt_mass_pos_finite κ f hf hpos C hbound a⟩

/-- The normalization mass of a jointly measurable bounded weight is
measurable in the data, as required for a tilted update.
Source: KM-OUTLINE-INT, §2. -/
theorem measurable_tiltMass :
    Measurable (fun a => (tiltMass κ f hf hpos C hbound a).val) :=
  hf.coe_nnreal_ennreal.lintegral_kernel_prod_right

/-- The positive normalized change of density of a probability kernel.
The weight is jointly measurable, strictly positive and uniformly bounded.
Source: KM-OUTLINE-INT, §2. -/
noncomputable def tiltedKernel : Kernel A X :=
  Kernel.withDensity κ (fun a x =>
    (tiltMass κ f hf hpos C hbound a).val⁻¹ * (f a x : ℝ≥0∞))

private theorem measurable_tilt_density :
    Measurable (Function.uncurry (fun a x =>
      (tiltMass κ f hf hpos C hbound a).val⁻¹ * (f a x : ℝ≥0∞))) :=
  ((measurable_tiltMass κ f hf hpos C hbound).comp measurable_fst).inv.mul
    hf.coe_nnreal_ennreal

/-- The tilted update has the stated normalized density, with a positive
finite denominator; this is the change-of-density formula for the update.
Source: KM-OUTLINE-INT, §2. -/
theorem tiltedKernel_apply (a : A) :
    tiltedKernel κ f hf hpos C hbound a = (κ a).withDensity (fun x =>
      (tiltMass κ f hf hpos C hbound a).val⁻¹ * (f a x : ℝ≥0∞)) :=
  Kernel.withDensity_apply κ (measurable_tilt_density κ f hf hpos C hbound) a

/-- The update kernel is a probability kernel.
Source: KM-OUTLINE-INT, §2. -/
instance isMarkovKernel_tiltedKernel : IsMarkovKernel (tiltedKernel κ f hf hpos C hbound) := by
  constructor
  intro a
  constructor
  rw [tiltedKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul _ hf.of_uncurry_left.coe_nnreal_ennreal]
  exact ENNReal.inv_mul_cancel (tiltMass κ f hf hpos C hbound a).property.1.ne'
    (tiltMass κ f hf hpos C hbound a).property.2.ne

end Tilt

end PathLaws.BrownianBridgeGibbs
