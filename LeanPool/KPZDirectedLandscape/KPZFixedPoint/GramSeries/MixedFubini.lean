/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.RankOneFamily
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint measurability and sections of the two evaluation determinants. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The determinant of the matrix obtained by evaluating each factor at every sample point. -/
def rankOneEvalDet {X : Type*} {k : ℕ} (a : Fin k → X → ℝ) (z : Fin k → X) : ℝ :=
  (Matrix.of fun i j => a i (z j)).det

/-- The product of the evaluation determinants for the left and right factors. -/
def rankOneEvalProduct {X Θ : Type*} [MeasurableSpace Θ] {k : ℕ}
    (f : RankOneFamily X Θ) (t : Fin k → Θ) (z : Fin k → X) : ℝ :=
  rankOneEvalDet (fun i => f.left (t i)) z * rankOneEvalDet (fun i => f.right (t i)) z

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {k : ℕ}

theorem rankOneEvalDet_measurable {a : Θ → X → ℝ}
    (ha : StronglyMeasurable (Function.uncurry a)) :
    Measurable (fun p : (Fin k → Θ) × (Fin k → X) =>
      rankOneEvalDet (fun i => a (p.1 i)) p.2) := by
  classical
  simp only [rankOneEvalDet, Matrix.det_apply', Matrix.of_apply]
  refine Finset.measurable_sum _ fun σ _ => measurable_const.mul ?_
  refine Finset.measurable_prod _ fun i _ => ?_
  have he : Measurable (fun p : (Fin k → Θ) × (Fin k → X) => (p.1 (σ i), p.2 i)) :=
    ((measurable_pi_apply (σ i)).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact ha.measurable.comp he

theorem rankOneEvalProduct_stronglyMeasurable {μ : Measure X} {f : RankOneFamily X Θ}
    (hf : RankOneIntegrable μ f) :
    StronglyMeasurable (Function.uncurry (rankOneEvalProduct (k := k) f)) :=
  ((rankOneEvalDet_measurable hf.measurable_left).mul
    (rankOneEvalDet_measurable hf.measurable_right)).stronglyMeasurable

/-- Coordinatewise square integrability holds for almost every tuple of parameters. -/
theorem rankOne_ae_square_tuple {μ : Measure X} {f : RankOneFamily X Θ}
    (hf : RankOneIntegrable μ f) :
    ∀ᵐ t : Fin k → Θ ∂Fredholm.tupleMeasure f.law k,
      ∀ i, Integrable (fun x => f.left (t i) x ^ 2) μ ∧
        Integrable (fun x => f.right (t i) x ^ 2) μ := by
  let := hf.sigmaFinite_law
  change ∀ᵐ t ∂Measure.pi (fun _ : Fin k => f.law), _
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => f.law) (i := i)).eventually
    (hf.square_left.and hf.square_right)

end KPZDirectedLandscape.KPZFixedPoint

end
