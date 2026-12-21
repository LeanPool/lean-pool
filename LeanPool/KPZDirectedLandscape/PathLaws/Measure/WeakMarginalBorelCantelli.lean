/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A generic weak-marginal consequence for summable limsup tails. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

/-- In the use of `E:onotation` in Proposition `P:longbound`, DOV §6 obtains
almost sure decay from weak marginal limits and summable limsup tails. This
generic implication supplies that measure-theoretic step; it does not establish
the Brownian last-passage asymptotic or its weak marginal hypothesis. -/
theorem ae_tendsto_zero_of_weak_marginals_summable_limsup
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k))
    (Q : ℕ → ℕ → ProbabilityMeasure ℝ)
    (hweak : ∀ k, Tendsto (fun n => Q n k) atTop (𝓝 (P.map (X k))))
    (hsum : ∀ ε : ℝ, 0 < ε →
      (∑' k : ℕ, limsup (fun n => (Q n k : Measure ℝ) {z | ε < |z|}) atTop) ≠ ∞) :
    ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun k => X k ω) atTop (𝓝 0) := by
  -- Portmanteau bounds each open threshold event by its limiting marginal tails.
  have hbound (ε : ℝ) (k : ℕ) :
      (P : Measure Ω) (X k ⁻¹' {z : ℝ | ε < |z|}) ≤
        limsup (fun n => (Q n k : Measure ℝ) {z | ε < |z|}) atTop := by
    have hopen : IsOpen {z : ℝ | ε < |z|} :=
      isOpen_lt continuous_const continuous_abs
    calc
      (P : Measure Ω) (X k ⁻¹' {z : ℝ | ε < |z|}) =
          (P.map (X k) : Measure ℝ) {z : ℝ | ε < |z|} := by
        exact (P.map_apply' (hX k).aemeasurable hopen.measurableSet).symm
      _ ≤ liminf (fun n => (Q n k : Measure ℝ) {z : ℝ | ε < |z|}) atTop :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hweak k) hopen
      _ ≤ limsup (fun n => (Q n k : Measure ℝ) {z : ℝ | ε < |z|}) atTop :=
        liminf_le_limsup
  -- Sum the event bounds to transfer finiteness to the limit law.
  have hfinite (ε : ℝ) (hε : 0 < ε) :
      (∑' k : ℕ, (P : Measure Ω) (X k ⁻¹' {z : ℝ | ε < |z|})) ≠ ∞ := by
    refine ne_top_of_le_ne_top (hsum ε hε) ?_
    exact ENNReal.tsum_le_tsum (fun k => hbound ε k)
  -- Apply the first Borel–Cantelli lemma at a countable sequence of thresholds.
  have hfinite_inv (j : ℕ) :
      (∑' k : ℕ, (P : Measure Ω)
        (X k ⁻¹' {z : ℝ | ((j : ℝ) + 1)⁻¹ < |z|})) ≠ ∞ := by
    apply hfinite
    positivity
  -- Almost surely, every reciprocal threshold is eventually avoided.
  filter_upwards [ae_all_iff.2 (fun j : ℕ => ae_eventually_notMem (hfinite_inv j))]
    with ω hω
  -- Reciprocal thresholds tending to zero imply convergence in the metric.
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω j] with k hk
  have hk' : ¬((j : ℝ) + 1)⁻¹ < |X k ω| := hk
  have hle : |X k ω| ≤ ((j : ℝ) + 1)⁻¹ := le_of_not_gt hk'
  have hlt : |X k ω| < ε :=
    hle.trans_lt (by simpa only [one_div] using hj)
  simpa [Real.dist_eq] using hlt
