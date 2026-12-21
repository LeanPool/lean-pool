/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.LateFloors
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! Weak convergence of finitely many independent geometric blocks. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem tendsto_geometricWalk_product {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    (n : TASEP.Positive → Fin m → ℕ)
    (hn : ∀ i, Tendsto (fun ε => ε.val * (n ε i : ℝ)) positiveAtZero (𝓝 (t i)))
    (F : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    Tendsto (fun ε => ∫ w : (i : Fin m) → Fin (n ε i) → ℕ,
      F (fun i => Real.sqrt ε.val * geometricWalk (w i) (n ε i))
        ∂(Measure.pi fun i => geometricSteps (n ε i))) positiveAtZero
      (𝓝 (∫ z, F z ∂(Measure.pi fun i => gaussianReal 0 (Real.toNNReal (2 * t i))))) := by
  let G (i : Fin m) : ProbabilityMeasure ℝ :=
    ⟨gaussianReal 0 (Real.toNNReal (2 * t i)), inferInstance⟩
  have h : Tendsto (fun ε i => geometricScaledLaw ε (n ε i)) positiveAtZero (𝓝 G) :=
    tendsto_pi_nhds.mpr fun i => tendsto_geometricScaledLaw (ht i) (fun ε => n ε i) (hn i)
  have hprod := (ProbabilityMeasure.continuous_pi.tendsto G).comp h
  have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod F
  have hintegral (ε : TASEP.Positive) :
      (∫ z, F z ∂(ProbabilityMeasure.pi fun i => geometricScaledLaw ε (n ε i)).toMeasure) =
      ∫ w : (i : Fin m) → Fin (n ε i) → ℕ,
        F (fun i => Real.sqrt ε.val * geometricWalk (w i) (n ε i))
          ∂(Measure.pi fun i => geometricSteps (n ε i)) := by
    let f (i : Fin m) (w : Fin (n ε i) → ℕ) := Real.sqrt ε.val * geometricWalk w (n ε i)
    have hf (i : Fin m) : Measurable (f i) :=
      (geometricWalk_measurable (n ε i)).const_mul _
    have hmap := Measure.pi_map_pi (μ := fun i => geometricSteps (n ε i))
      (f := f) fun i => (hf i).aemeasurable
    change (∫ z, F z ∂(Measure.pi fun i => (geometricSteps (n ε i)).map (f i))) = _
    rw [← hmap, integral_map]
    · exact (measurable_pi_iff.mpr fun i => (hf i).comp (measurable_pi_apply i)).aemeasurable
    · exact F.continuous.measurable.aestronglyMeasurable
  exact hF.congr hintegral

end KPZDirectedLandscape.KPZFixedPoint
