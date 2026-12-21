/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Kernel borel tests -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws

/-- Fixed-event auxiliary for Corwin–Hammond, §6, equation (57). The paper uses
a monotone-class argument on cylinder products. This helper instead consumes
equality on all bounded continuous tests and applies finite Borel measure
uniqueness to the actual and predicted finite measures, then transfers the
resulting identity to the requested bounded Borel test. -/
theorem kernel_borel_test_integral_eq_of_bounded_continuous
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [TopologicalSpace S]
    [BorelSpace S] [HasOuterApproxClosed S]
    (P : Measure Ω) [IsFiniteMeasure P] (K : Kernel Ω S) [IsFiniteKernel K]
    (Y : Ω → S) (hY : Measurable Y) (E : Set Ω)
    (h : ∀ f : BoundedContinuousFunction S ℝ,
      (∫ ω in E, f (Y ω) ∂P) = ∫ ω in E, (∫ y, f y ∂K ω) ∂P)
    (F : S → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    (∫ ω in E, F (Y ω) ∂P) = ∫ ω in E, (∫ y, F y ∂K ω) ∂P := by
  -- Integrate against the actual readout law on the restricted event.
  have hmap (G : S → ℝ) (hG : Measurable G) :
      (∫ y, G y ∂(P.restrict E).map Y) = ∫ ω in E, G (Y ω) ∂P := by
    exact integral_map hY.aemeasurable hG.aestronglyMeasurable
  -- The second marginal of the kernel composition-product gives the prediction.
  have hsnd (G : S → ℝ) (hG : Measurable G) (D : ℝ)
      (hD : ∀ y, ‖G y‖ ≤ D) :
      (∫ y, G y ∂((P.restrict E).compProd K).snd) =
        ∫ ω in E, (∫ y, G y ∂K ω) ∂P := by
    rw [Measure.snd, integral_map measurable_snd.aemeasurable
      hG.aestronglyMeasurable]
    exact Measure.integral_compProd (μ := P.restrict E) (κ := K)
      (f := fun z : Ω × S => G z.2)
      ⟨(hG.comp measurable_snd).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded
          (Filter.Eventually.of_forall fun z : Ω × S => hD z.2)⟩
  -- The bounded continuous tests identify the two finite measures.
  have hμν : (P.restrict E).map Y = ((P.restrict E).compProd K).snd := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [hmap f f.measurable, hsnd f f.measurable ‖f‖ f.norm_coe_le_norm]
    exact h f
  -- Apply that measure identity to the bounded Borel test.
  rw [← hmap F hF, ← hsnd F hF C hC, hμν]

end PathLaws
