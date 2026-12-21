/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.UpdateAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOneLevel.BasicAux
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap

/-! Shared normalization for Toda bridge weights. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PathLaws.Polymer.OCY.TodaBridgeNormalization

private theorem finite_time (a b : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)) := by
  constructor
  rw [comap_subtype_coe_apply measurableSet_Icc, Subtype.coe_image_univ]
  exact measure_Icc_lt_top

/-- Compact-time weight properties via `ContinuousOn.integrableOn_compact` and
`StronglyMeasurable.integral_prod_right'`. -/
theorem weight_data {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] {a b : ℝ} (V : A → Set.Icc a b → ℝ)
    (hc : Continuous (Function.uncurry V)) (hn : ∀ p u, 0 ≤ V p u) :
    let τ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)
    (∀ p, Integrable (V p) τ) ∧
      Measurable (fun p => Real.exp (-(∫ u, V p u ∂τ))) ∧
      (∀ p, 0 < Real.exp (-(∫ u, V p u ∂τ)) ∧
        Real.exp (-(∫ u, V p u ∂τ)) ≤ 1) := by
  have := finite_time a b
  refine ⟨fun p => ?_, ?_, fun p => ⟨Real.exp_pos _, ?_⟩⟩
  · -- Compactness gives time integrability.
    simpa only [integrableOn_univ, Function.comp_def, Function.uncurry, id_eq] using
      (hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (μ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)) isCompact_univ
  · -- Integrate measurably in the time variable.
    exact hc.stronglyMeasurable.integral_prod_right'.measurable.neg.exp
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg (hn p)))

/-- Positive bounded weights normalize probability measures, using
`integral_pos_iff_support_of_nonneg`. -/
theorem bounded_weight {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (r : A → ℝ) (hm : Measurable r)
    (hp : ∀ p, 0 < r p) (hb : ∀ p, r p ≤ 1) :
    Integrable r μ ∧ 0 < ∫ p, r p ∂μ ∧
      IsProbabilityMeasure ((ENNReal.ofReal (∫ p, r p ∂μ))⁻¹ •
        μ.withDensity (fun p => ENNReal.ofReal (r p))) := by
  -- Boundedness gives integrability and positivity gives positive mass.
  have hi : Integrable r μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_pos (hp p)]; exact hb p)
  have hz : 0 < ∫ p, r p ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun p => (hp p).le) hi]
    have hs : Function.support r = univ := by
      ext p
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (hp p).ne'
    rw [hs, measure_univ]
    exact zero_lt_one
  -- Normalize the density by its positive finite mass.
  refine ⟨hi, hz, ⟨?_⟩⟩
  rw [smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun p => (hp p).le), smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top

/-- The accepted `BrownianBridgeGibbs.tiltedKernel` normalizes product fibers. -/
theorem normalized_product {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : A → ℝ) (hc : Measurable c) (hcp : ∀ a, 0 < c a)
    (f : A → X → ℝ) (hf : Measurable (Function.uncurry f))
    (hfp : ∀ a x, 0 < f a x) (hfb : ∀ a x, f a x ≤ 1) (d : ℝ≥0∞) :
    (∀ a, Integrable (f a) ν ∧ 0 < ∫ x, f a x ∂ν) ∧
    ∃ B : Kernel A X, IsMarkovKernel B ∧
      (∀ a, B a = (ENNReal.ofReal (∫ x, f a x ∂ν))⁻¹ •
        ν.withDensity (fun x => ENNReal.ofReal (f a x))) ∧
      let J := (μ.prod ν).withDensity (fun q => d * ENNReal.ofReal (c q.1 * f q.1 q.2))
      J = J.fst ⊗ₘ B := by
  have hdata (a) := bounded_weight ν (f a) hf.of_uncurry_left (hfp a) (hfb a)
  refine ⟨fun a => ⟨(hdata a).1, (hdata a).2.1⟩, ?_⟩
  -- Normalize the positive top weight with the accepted tilted-kernel construction.
  let κ := Kernel.const A ν
  let w : A → X → ℝ≥0 := fun a x => ⟨f a x, (hfp a x).le⟩
  have hw : Measurable (Function.uncurry w) := hf.subtype_mk
  have hwp : ∀ a x, 0 < w a x := fun a x => hfp a x
  have hwb : ∀ a x, w a x ≤ 1 := fun a x => hfb a x
  have hwreal (a x) : (w a x : ℝ≥0∞) = ENNReal.ofReal (f a x) :=
    (ENNReal.ofReal_coe_nnreal (p := w a x)).symm
  let B := BrownianBridgeGibbs.tiltedKernel κ w hw hwp 1 hwb
  have : IsMarkovKernel B := inferInstance
  let m := fun a => (BrownianBridgeGibbs.tiltMass κ w hw hwp 1 hwb a).val
  have hm : Measurable m := BrownianBridgeGibbs.measurable_tiltMass κ w hw hwp 1 hwb
  have hmp (a) : m a ≠ 0 :=
    (BrownianBridgeGibbs.tiltMass κ w hw hwp 1 hwb a).property.1.ne'
  have hmt (a) : m a ≠ ∞ :=
    (BrownianBridgeGibbs.tiltMass κ w hw hwp 1 hwb a).property.2.ne
  have hmass (a) : m a = ENNReal.ofReal (∫ x, f a x ∂ν) := by
    dsimp [m, BrownianBridgeGibbs.tiltMass, κ]
    simp_rw [hwreal]
    exact (ofReal_integral_eq_lintegral_ofReal
      (hdata a).1 (ae_of_all _ fun x => (hfp a x).le)).symm
  refine ⟨B, inferInstance, fun a => ?_, ?_⟩
  · rw [BrownianBridgeGibbs.tiltedKernel_apply]
    change ν.withDensity (fun x => (m a)⁻¹ * (w a x : ℝ≥0∞)) = _
    rw [hmass]
    rw [← withDensity_smul _ hf.of_uncurry_left.ennreal_ofReal]
    congr 1
    funext x
    exact congrArg (fun t => (ENNReal.ofReal (∫ x, f a x ∂ν))⁻¹ * t)
      (hwreal a x)
  · -- The lower marginal has density d * c * Z; its Z cancels the fiber denominator.
    let L := μ.withDensity (fun a => d * ENNReal.ofReal (c a) * m a)
    have hL : Measurable (fun a => d * ENNReal.ofReal (c a) * m a) :=
      (measurable_const.mul hc.ennreal_ofReal).mul hm
    have hg : Measurable (Function.uncurry
        (fun a x => (m a)⁻¹ * (w a x : ℝ≥0∞))) :=
      (hm.comp measurable_fst).inv.mul hw.coe_nnreal_ennreal
    have heq : L ⊗ₘ B =
        (μ.prod ν).withDensity (fun q => d * ENNReal.ofReal (c q.1 * f q.1 q.2)) := by
      have : IsSFiniteKernel (κ.withDensity
          (fun a x => (m a)⁻¹ * (w a x : ℝ≥0∞))) :=
        inferInstanceAs (IsSFiniteKernel B)
      change (μ.withDensity _) ⊗ₘ
        (κ.withDensity (fun a x => (m a)⁻¹ * (w a x : ℝ≥0∞))) = _
      rw [Measure.withDensity_compProd_withDensity hL hg, Measure.compProd_const]
      congr 1
      funext q
      rw [← mul_assoc, mul_assoc (d * ENNReal.ofReal (c q.1)),
        ENNReal.mul_inv_cancel (hmp q.1) (hmt q.1), mul_one,
        ENNReal.ofReal_mul (hcp q.1).le]
      rw [hwreal, mul_assoc]
    dsimp only
    rw [← heq, Measure.fst_compProd]

end PathLaws.Polymer.OCY.TodaBridgeNormalization
