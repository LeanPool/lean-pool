/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Lp contraction for the regular conditional probability of a readout -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace C173

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
variable {μ : Measure X} [IsFiniteMeasure μ] {obs : X → Y}

/-- Pushing a real integrable function through the readout kernel cannot
increase its `Lp` seminorm for `p ≥ 1`. -/
theorem condDistrib_integral_eLpNorm_le (hobs : Measurable obs) {f : X → ℝ}
    (hf : Integrable f μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun y ↦ ∫ x, f x ∂condDistrib id obs μ y) p (μ.map obs) ≤ eLpNorm f p μ := by
  let g := fun y ↦ ∫ x, f x ∂condDistrib id obs μ y
  have hI := hf.comp_snd_map_prodMk hobs.aemeasurable
  have hG : AEStronglyMeasurable g (μ.map obs) :=
    (hI.integral_condDistrib_map hobs.aemeasurable aemeasurable_id).aestronglyMeasurable
  have heq := condExp_ae_eq_integral_condDistrib_id hobs hf
  change eLpNorm g p (μ.map obs) ≤ _
  rw [eLpNorm_map_measure hG hobs.aemeasurable]
  exact (eLpNorm_congr_ae heq.symm).le.trans (eLpNorm_condExp_le_eLpNorm f hp)

/-- The regular conditional probability preserves the same seminorm bound
for a difference of two projected integrable functions. -/
theorem condDistrib_integral_sub_eLpNorm_le (hobs : Measurable obs) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun y ↦ (∫ x, f x ∂condDistrib id obs μ y) - ∫ x, g x ∂condDistrib id obs μ y)
      p (μ.map obs) ≤ eLpNorm (fun x ↦ f x - g x) p μ := by
  have hfI := hf.comp_snd_map_prodMk hobs.aemeasurable
  have hgI := hg.comp_snd_map_prodMk hobs.aemeasurable
  have hF := ((hfI.aestronglyMeasurable.ae_integrable_condDistrib_map_iff
    hobs.aemeasurable aemeasurable_id).2 hfI).1
  have hG := ((hgI.aestronglyMeasurable.ae_integrable_condDistrib_map_iff
    hobs.aemeasurable aemeasurable_id).2 hgI).1
  refine (eLpNorm_congr_ae ?_).le.trans (condDistrib_integral_eLpNorm_le hobs (hf.sub hg) hp)
  filter_upwards [hF, hG] with y hyF hyG
  exact (integral_sub hyF hyG).symm

end C173
