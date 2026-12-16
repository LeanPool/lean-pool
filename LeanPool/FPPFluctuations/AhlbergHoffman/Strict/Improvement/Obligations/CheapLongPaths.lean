/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Percolation.LongPathsHighEdges
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CheapLongPathsAux

/-!
# Long simple paths of small clipped cost are unlikely

Source: Part V, Section 2 (remark after Lemma 2.1): a simple path of length `j ≥ m` with raw cost
`≤ ε₀ j`, `ε₀ = b_hi θ/2`, has probability at most `C e^{-cm}`. Derived from
`AhlbergHoffman.Strict.measure_longPaths_fewHigh_le` (Part V, Lemma 2.1 and Section 2): for clip
levels `M ≥ M₀ ≥ max(1, b_hi)`
every marked edge still costs at least `b_hi`. The statement is exactly that of
`AhlbergHoffman.Strict.measure_longPaths_cheap_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Long simple paths of small clipped cost are exponentially unlikely, uniformly in clip levels
(Part V, Section 2).
-/
theorem cheapLongPaths
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∃ M₀ : ℝ≥0, 1 ≤ M₀ ∧
      ∀ (P : Measure Config) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ (V : Finset (ℤ × ℤ)) (m : ℕ), 1 ≤ m →
          ∀ M : ℝ≥0∞, (M₀ : ℝ≥0∞) ≤ M →
            P {ω | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
              γ.IsPath ∧ m ≤ γ.length ∧
              (γ.darts.map fun d =>
                (min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) M).toReal).sum
                  ≤ ε * γ.length} ≤
              ENNReal.ofReal (C * V.card * Real.exp (-c * m)) := by
  obtain ⟨bHi, hbHi, -, θ, c, C, hθ, hc, hC, hfew⟩ :=
    AhlbergHoffman.Strict.measure_longPaths_fewHigh_le F hAtom
  have hbpos : (0 : ℝ) < bHi := by exact_mod_cast lt_of_le_of_lt zero_le hbHi
  refine ⟨(bHi : ℝ) * θ / 2, c, C, by positivity, hc, hC, max 1 bHi, le_max_left _ _, ?_⟩
  intro P _ hP V m hm M hM
  refine le_trans (measure_mono ?_) (hfew P hP V m hm)
  rintro ω ⟨x, hx, y, γ, hpath, hlen, hcost⟩
  refine ⟨x, hx, y, γ, hpath, hlen, ?_⟩
  by_contra hnot
  rw [not_lt] at hnot
  have hbM : (bHi : ℝ≥0∞) ≤ M := le_trans (by exact_mod_cast le_max_right 1 bHi) hM
  have hlen_pos : (0 : ℝ) < γ.length := by exact_mod_cast lt_of_lt_of_le hm hlen
  have hsum := mul_length_filter_le_sum γ.darts
    (fun d => (min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) M).toReal) (bHi : ℝ)
    (fun d => decide (bHi < ω ⟨d.edge, d.edge_mem⟩))
    (fun d _ => ENNReal.toReal_nonneg)
    (fun d _ hd => le_toReal_min_of_lt hbM (of_decide_eq_true hd))
  nlinarith [mul_pos hbpos hθ, mul_pos (mul_pos hbpos hθ) hlen_pos]

end AhlbergHoffman.Strict.Improvement
