/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.Initialization
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.Improvement
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg

/-!
# Absence of flat faces

Source: Part V, Section 10 (proof of Theorem 1.1, first paragraph): fix the progression and size
threshold of Proposition 9.1, initialize one pair beyond it by Proposition 3.4 with `β₀ ≤ C_s
f(n₀)`, apply
Proposition 9.1 `⌈β₀⌉` times (permitted because the bound is nondecreasing and `β` decreases),
contradicting
`β ≥ 1` (3.7).
Lean inputs: `initialization` (Prop 3.4), `improvement` (Prop 9.1), `periodMean_nonneg` (Lemma 3.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- No maximal contact segment of the shape ball exists (Part V, Section 10). -/
theorem noFlatFace
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) : False := by
  classical
  -- initialization (Prop 3.4), for every road geometry
  have hinit := fun g : RoadGeometry f => initialization P F hPF p hp hMoment hAtom μ hμ f g
  choose B hBmono hB1 hBlim hBpair using hinit
  -- improvement (Prop 9.1) for these bounds
  obtain ⟨g, D, hD, q, N, himp⟩ := improvement P F hPF p hp hMoment hAtom μ hμ f B hBlim
  obtain ⟨q', N', hpair⟩ := hBpair g
  -- an initial scale beyond both thresholds, in both progressions
  set n₀ : ℕ+ := q * q' * (N + N') with hn₀
  have hqn₀ : (q : ℕ) ∣ (n₀ : ℕ) := by
    rw [hn₀]; push_cast
    exact Dvd.dvd.mul_right (Dvd.intro _ rfl) _
  have hq'n₀ : (q' : ℕ) ∣ (n₀ : ℕ) := by
    rw [hn₀]; push_cast
    exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
  have hNn₀ : N ≤ n₀ := by
    rw [← PNat.coe_le_coe]; rw [hn₀]; push_cast
    have h1 : 1 ≤ (q : ℕ) * (q' : ℕ) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero q.ne_zero
      q'.ne_zero)
    nlinarith [Nat.le_add_right (N : ℕ) (N' : ℕ)]
  have hN'n₀ : N' ≤ n₀ := by
    rw [← PNat.coe_le_coe]; rw [hn₀]; push_cast
    have h1 : 1 ≤ (q : ℕ) * (q' : ℕ) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero q.ne_zero
      q'.ne_zero)
    nlinarith [Nat.le_add_left (N' : ℕ) (N : ℕ)]
  obtain ⟨π₀, hπ₀⟩ := hpair n₀ hq'n₀ hN'n₀
  -- iterate the improvement
  have hiter : ∀ j : ℕ, ∃ n : ℕ+, n₀ ≤ n ∧ (q : ℕ) ∣ (n : ℕ) ∧
      ∃ π : RoadPair P g n, π.value ≤ B g n₀ - j := by
    intro j
    induction j with
    | zero => exact ⟨n₀, le_rfl, hqn₀, π₀, by simpa using hπ₀⟩
    | succ j ih =>
      obtain ⟨n, hn₀n, hqn, π, hπ⟩ := ih
      have hle : π.value ≤ B g n := by
        have := hBmono g hn₀n
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      obtain ⟨π', hπ'⟩ := himp n hqn (hNn₀.trans hn₀n) π hle
      refine ⟨D * n, ?_, ?_, π', ?_⟩
      · refine hn₀n.trans ?_
        rw [← PNat.coe_le_coe]; push_cast
        have hD' : 2 ≤ (D : ℕ) := hD
        nlinarith [n.pos]
      · push_cast
        exact Dvd.dvd.mul_left hqn _
      · push_cast
        linarith
  obtain ⟨n, -, -, π, hπ⟩ := hiter ⌈B g n₀⌉₊
  have hceil : B g n₀ ≤ (⌈B g n₀⌉₊ : ℝ) := Nat.le_ceil _
  -- `β ≥ 1` for every pair (Lemma 3.3)
  have h1 : 1 ≤ π.value := by
    have h0 := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
    unfold RoadPair.value
    have hmax := le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB)
    linarith
  linarith

end AhlbergHoffman.Strict.Improvement
