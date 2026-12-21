/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Final

/-!
# Three formulations of the Kepler conjecture

These theorems state the counting bound and both asymptotic density equalities
in the vocabularies used by Flyspeck, Sphere-Packing-Lean, and lean-eval.
-/

@[expose] public section

namespace Kepler.Spec

open MeasureTheory Metric Set Filter

/-! ## 1. Flyspeck Counting Formulation (Zero Custom Definitions) -/

/-- **The Kepler Conjecture** (Flyspeck `the_kepler_conjecture`, fully unfolded to Mathlib):
    for any packing `V ⊆ ℝ³` of distance-`≥ 2` centers, `∃ c, ∀ r ≥ 1, |(V ∩ ball 0 r)| ≤ π r³ / √18
    + c r²`. -/
theorem the_kepler_conjecture_e2e :
    ∀ V : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ u ∈ V, ∀ v ∈ V, dist u v < 2 → u = v) →
      ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
        ((V ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).ncard : ℝ) ≤
          Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2 :=
  Kepler.the_kepler_conjecture_e2e

/-- Canonical alias matching `Kepler.TheKeplerConjectureStmt` (`Kepler.Statement`). -/
theorem the_kepler_conjecture : Kepler.TheKeplerConjectureStmt :=
  Kepler.the_kepler_conjecture

/-! ## 2. SAIR Mathathon P15 / `Sphere-Packing-Lean` (`ENNReal`) Formulation -/

/-- Definitional fidelity check for `SpherePackingConstant`. -/
example (d : ℕ) :
    SpherePackingBridge.SpherePackingConstant d =
      ⨆ S : SpherePackingBridge.SpherePacking d,
        Filter.limsup
          (fun R : ℝ =>
            MeasureTheory.volume
              ((⋃ x : S.centers, Metric.ball (x : EuclideanSpace ℝ (Fin d)) (S.separation / 2)) ∩
                Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) /
              MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))
          Filter.atTop :=
  rfl

/-- **SAIR Mathathon P15 theorem** (upper bound + unconditional FCC lower bound). -/
theorem spherePackingConstant_three_eq :
    SpherePackingBridge.SpherePackingConstant 3 =
      ENNReal.ofReal (Real.pi / Real.sqrt 18) :=
  Kepler.spherePackingConstant_three_eq

/-! ## 3. `lean-eval` (`ℝ`) Formulation -/

/-- Definitional fidelity check for `LeanEvalBridge.Δ`. -/
example (d : ℕ) :
    LeanEvalBridge.Δ d =
      sSup { δ : ℝ |
        ∃ X : Set (EuclideanSpace ℝ (Fin d)),
          X.Pairwise (fun x y => Disjoint (Metric.ball x 1) (Metric.ball y 1)) ∧
          Filter.limsup
            (fun R : ℝ =>
              (MeasureTheory.volume
                ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal
                  /
                (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal)
            Filter.atTop = δ } :=
  rfl

/-- **`lean-eval` theorem** (upper bound + unconditional FCC lower bound). -/
theorem leanEval_delta_three_eq :
    LeanEvalBridge.Δ 3 = Real.pi / Real.sqrt 18 :=
  Kepler.leanEval_delta_three_eq

end Kepler.Spec

end
