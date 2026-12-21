/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.FieldProbability.Holder.Seminorm
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Bounded
import LeanPool.KPZDirectedLandscape.FieldProbability.Chain.CountableBound
import Mathlib.Topology.MetricSpace.Sequences

/-!
# All-pair Hölder moments

Apply the countable-pair chaining estimate to evaluations on a countable dense
subset. Pathwise equality of the two suprema gives the same bound on the whole
compact domain.
-/

public section

namespace KPZDirectedLandscape.FieldProbability

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- The Hölder moment bound for an index space with polynomial covering numbers. The
constant depends on the covering data and exponents, uniformly over all laws. -/
theorem exists_holderSeminormPow_moment_le (C₀ Q : ℝ) (p : ℝ≥0) (q : ℝ) (β : ℝ≥0)
    (hC₀ : 0 < C₀) (hQ : 0 < Q) (hp : 0 < p) (hq : Q < q)
    (hβ : (β : ℝ) ∈ Ioo 0 ((q - Q) / (p : ℝ))) :
    ∃ B : ℝ → ℝ≥0, ∀ (K : Type*) [MetricSpace K] [CompactSpace K],
      (∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ Metric.diam (univ : Set K) →
        ∃ s : Finset K, (s.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-Q) ∧
          ∀ x : K, ∃ y ∈ s, dist x y ≤ r) →
      ∀ (A : ℝ≥0) (μ : ProbabilityMeasure C(K, ℝ)),
        (∀ x y : K, ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ (p : ℝ)) ∂(μ : Measure C(K, ℝ)) ≤
          ENNReal.ofReal ((A : ℝ) * dist x y ^ q)) →
        ∫⁻ f, holderSeminormPow p β f ∂(μ : Measure C(K, ℝ)) ≤
          (A : ℝ≥0∞) * (B (Metric.diam (univ : Set K)) : ℝ≥0∞) := by
  obtain ⟨B, hB⟩ := exists_countable_fieldPair_moment_le C₀ Q p q β hC₀ hQ hp hq hβ
  refine ⟨B, ?_⟩
  intro K _ _ hcover A μ hinc
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense K
  simp_rw [holderSeminormPow_eq_iSup_dense hD p β]
  exact hB K hcover C(K, ℝ) (μ : Measure C(K, ℝ)) D hDc
    (fun x f => f x) A (fun x => (continuous_eval_const (x : K)).measurable)
    (fun x y => hinc x y)

end KPZDirectedLandscape.FieldProbability
