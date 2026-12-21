/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Ordered finite evaluation laws for real-valued continuous fields. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZDirectedLandscape.FieldProbability

/-- The ordered joint law of finitely many evaluations of a continuous field. -/
@[expose] noncomputable def fieldMarginal {X : Type*} [TopologicalSpace X]
    {m : ℕ} (a : Fin m → X) (μ : ProbabilityMeasure C(X, ℝ)) :
    ProbabilityMeasure (Fin m → ℝ) :=
  μ.map (fun f i => f (a i))

/-- Evaluating a field at a fixed array of points is continuous in the compact-open topology. -/
theorem continuous_fieldMarginal_eval {X : Type*} [TopologicalSpace X]
    {m : ℕ} (a : Fin m → X) :
    Continuous (fun (f : C(X, ℝ)) (i : Fin m) => f (a i)) :=
  continuous_pi fun i => continuous_eval_const (a i)

/-- The ordered array of evaluations of a field is measurable. -/
theorem measurable_fieldMarginal_eval {X : Type*} [TopologicalSpace X]
    {m : ℕ} (a : Fin m → X) :
    Measurable (fun (f : C(X, ℝ)) (i : Fin m) => f (a i)) :=
  (continuous_fieldMarginal_eval a).measurable

/-- The underlying measure of an ordered evaluation law is the corresponding pushforward. -/
theorem toMeasure_fieldMarginal {X : Type*} [TopologicalSpace X]
    {m : ℕ} (a : Fin m → X) (μ : ProbabilityMeasure C(X, ℝ)) :
    (fieldMarginal a μ : Measure (Fin m → ℝ)) =
      (μ : Measure C(X, ℝ)).map (fun f i => f (a i)) :=
  μ.toMeasure_map

end KPZDirectedLandscape.FieldProbability
