/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EntropyTensorizationAuxBasic

/-! # Entropy under averaging and the two-factor tensorization inequality -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Improvement.EntropyTensorization

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {f : α × β → ℝ} {a b : ℝ}

theorem BM.ent_right (hf : BM f) (ha : 0 < a) (hfa : ∀ z, a ≤ f z) :
    BM (fun x => ent ν (fun y => f (x, y))) := by
  have hg := hf.integral_right ν
  have hgLower : ∀ x, a ≤ ∫ y, f (x, y) ∂ν := by
    intro x
    simpa using integral_mono (integrable_const a)
      ((hf.comp measurable_prodMk_left).integrable ν) (fun y => hfa (x, y))
  exact ((hf.mul (hf.log ha hfa)).integral_right ν).sub (hg.mul (hg.log ha hgLower))

theorem ent_average_le (hf : BM f) (ha : 0 < a) (hfab : ∀ z, a ≤ f z ∧ f z ≤ b) :
    ent μ (fun x => ∫ y, f (x, y) ∂ν) ≤ ∫ y, ent μ (fun x => f (x, y)) ∂ν := by
  let g : α → ℝ := fun x => ∫ y, f (x, y) ∂ν
  have hg : BM g := hf.integral_right ν
  have hga : ∀ x, a ≤ g x := fun x =>
    (integral_bounds (hf.comp measurable_prodMk_left) (fun y => hfab (x, y))).1
  have hgl := hg.log ha hga
  have hc : BM (fun z : α × β => f z * Real.log (g z.1)) :=
    hf.mul (hgl.comp measurable_fst)
  have hfs := hf.comp measurable_swap
  have hcAvg : BM (fun y => ∫ x, f (x, y) * Real.log (g x) ∂μ) :=
    (hc.comp measurable_swap).integral_right μ
  have hfAvg : BM (fun y => ∫ x, f (x, y) ∂μ) := hfs.integral_right μ
  have hleft : Integrable (fun y => (∫ x, f (x, y) * Real.log (g x) ∂μ) -
      (∫ x, f (x, y) ∂μ) * Real.log (∫ x, g x ∂μ)) ν :=
    (hcAvg.sub (hfAvg.mul (BM.const _))).integrable ν
  have hi := integral_mono hleft ((hfs.ent_right ha (fun z => (hfab z.swap).1)).integrable ν)
    (fun y => ent_support (hf.comp measurable_prodMk_right) hg ha ha
      (fun x => (hfab (x, y)).1) hga)
  rw [integral_sub (hcAvg.integrable ν) ((hfAvg.mul (BM.const _)).integrable ν),
    integral_mul_const] at hi
  have heq : (∫ y, ∫ x, f (x, y) * Real.log (g x) ∂μ ∂ν) =
      ∫ x, g x * Real.log (g x) ∂μ := by
    rw [← integral_integral_swap (hc.integrable (μ.prod ν))]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => integral_mul_const _ _))
  have heq' : (∫ y, ∫ x, f (x, y) ∂μ ∂ν) = ∫ x, g x ∂μ :=
    (integral_integral_swap (f := fun x y => f (x, y)) (hf.integrable (μ.prod ν))).symm
  rw [heq, heq'] at hi
  exact hi

/-- The entropy chain rule for a product probability measure. -/
theorem ent_chain (hf : BM f) (ha : 0 < a) (hfab : ∀ z, a ≤ f z ∧ f z ≤ b) :
    ent (μ.prod ν) f = (∫ x, ent ν (fun y => f (x, y)) ∂μ) +
      ent μ (fun x => ∫ y, f (x, y) ∂ν) := by
  have hg := hf.integral_right ν
  have hga : ∀ x, a ≤ ∫ y, f (x, y) ∂ν := fun x =>
    (integral_bounds (hf.comp measurable_prodMk_left) (fun y => hfab (x, y))).1
  have hfl := hf.mul (hf.log ha (fun z => (hfab z).1))
  have h1 := (hfl.integral_right ν).integrable μ
  have h2 := (hg.mul (hg.log ha hga)).integrable μ
  unfold ent
  rw [integral_sub h1 h2, integral_prod _ (hfl.integrable (μ.prod ν)),
    integral_prod _ (hf.integrable (μ.prod ν))]
  ring

/-- Tensorization for two coordinate groups. -/
theorem ent_prod_le (hf : BM f) (ha : 0 < a) (hfab : ∀ z, a ≤ f z ∧ f z ≤ b) :
    ent (μ.prod ν) f ≤ (∫ x, ent ν (fun y => f (x, y)) ∂μ) +
      ∫ y, ent μ (fun x => f (x, y)) ∂ν := by
  rw [ent_chain (μ := μ) (ν := ν) hf ha hfab]
  exact add_le_add le_rfl (ent_average_le (μ := μ) (ν := ν) hf ha hfab)

end AhlbergHoffman.Strict.Improvement.EntropyTensorization
