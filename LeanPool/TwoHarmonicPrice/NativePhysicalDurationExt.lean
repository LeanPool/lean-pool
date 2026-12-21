/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalDurationIntegral
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Native Physical Duration Ext -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

/-- Names the space of lifted paths on the torus with the model's periods. -/
abbrev Paths :=
  TorusLiftedPath p
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem cont_expect (φ : ℝ → Ω → Paths) (m : Measurable (Function.uncurry φ))
    (c : ∀ x, Continuous (φ · x)) (f : Paths →ᵇ ℝ≥0) :
    Continuous (fun t => ∫⁻ x, (f (φ t x) : ℝ≥0∞) ∂μ) := by
  let g (t : ℝ) (x : Ω) := (f (φ t x) : ℝ)
  have a (t) : AEStronglyMeasurable (g t) μ :=
    (NNReal.continuous_coe.measurable.comp
        (f.continuous.measurable.comp
          (m.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  let z : Paths := (0, ⟨0, rfl⟩)
  obtain ⟨K, H⟩ := f.bounded
  have b (t) : ∀ᵐ x ∂μ, ‖g t x‖ ≤ K + dist (f z) 0 :=
    ae_of_all _ fun x => by
      have l := (dist_triangle (f (φ t x)) (f z) 0).trans (add_le_add_left (H _ _) _)
      simpa [g, NNReal.dist_eq] using l
  have l (t) : Integrable (g t) μ := Integrable.of_bound (a t) _ (b t)
  have e (t) : ENNReal.ofReal (∫ x, g t x ∂μ) = ∫⁻ x, (f (φ t x) : ℝ≥0∞) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (l t) (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
    simp [g]
  simp_rw [← e]
  exact
    ENNReal.continuous_ofReal.comp
      (continuous_of_dominated a b (integrable_const _)
        (ae_of_all _ fun x => NNReal.continuous_coe.comp (f.continuous.comp (c x))))

theorem every_time (φ ψ : ℝ → Ω → Paths) (m : Measurable (Function.uncurry φ))
    (n : Measurable (Function.uncurry ψ)) (c : ∀ x, Continuous (φ · x))
    (d : ∀ x, Continuous (ψ · x))
    (h :
      ∀ g : ℝ × Paths → ℝ≥0∞,
        Measurable g →
          (∫⁻ t, ∫⁻ x, g (t, φ t x) ∂μ ∂durLaw) = ∫⁻ t, ∫⁻ x, g (t, ψ t x) ∂μ ∂durLaw)
    (t : ℝ) (ht : 0 ≤ t) : μ.map (φ t) = μ.map (ψ t) := by
  have a (s) : Measurable (φ s) := m.comp (measurable_const.prodMk measurable_id)
  have b (s) : Measurable (ψ s) := n.comp (measurable_const.prodMk measurable_id)
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have u := cont_expect μ φ m c f
  have v := cont_expect μ ψ n d f
  have k : Measurable (fun x => (f x : ℝ≥0∞)) := f.continuous.measurable.coe_nnreal_ennreal
  rw [lintegral_map k (a t), lintegral_map k (b t)]
  refine
    Measure.eqOn_of_ae_eq (μ := volume) (s := Ici 0)
      (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite u.measurable v.measurable ?_)
      u.continuousOn v.continuousOn (by rw [interior_Ici, closure_Ioi])
      (show t ∈ Ici 0 from ht)
  intro s hs _
  rw [← lintegral_indicator hs, ← lintegral_indicator hs]
  let g : ℝ × Paths → ℝ≥0∞ := (Prod.fst ⁻¹' s).indicator fun z => (f z.2 : ℝ≥0∞)
  have e (w : ℝ → Ω → Paths) (r : ℝ) :
    s.indicator (fun a => ∫⁻ x, (f (w a x) : ℝ≥0∞) ∂μ) r = ∫⁻ x, g (r, w r x) ∂μ := by
    by_cases hr : r ∈ s <;> simp [g, Set.indicator, hr]
  simp_rw [e]
  exact h g ((k.comp measurable_snd).indicator (measurable_fst hs))

end Actual
end C201.AppendixB.Selector.Common.Restart
