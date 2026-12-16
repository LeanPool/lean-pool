/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinThirdLargestAux

/-!
# Tail bounds for third-largest values

Source: Part V, Section 6.2. Setting as in `thin_square_comparison`: `Y k`, `k ∈ ℤ²`, nonnegative
independent with `E Y k ≤ A₀` (the paper takes `A₀ = C₀ + C₁`: "Taking a square about one site gives
`E Y_z ≤ C₀ + C₁`", Part V, Section 6.2), and pairwise disjoint finite groups `G idx` of at most `m`
sites. Write `D_idx` for the
third largest value of `Y` on the group, counting distinct sites (the largest value of the minimum
over the
3-element subsets of the group; `0` if the group has fewer than three sites, "a missing order
statistic is zero").
The `D_idx` are independent across groups and `P(D_idx > t) ≤ C(m,3) (A₀/t)³` for `t ≥ 1` (Markov
and independence).
By Corollary 6.2 (`integrated_tails`, with `q = 1` and the tail `A t⁻³`) applied on the index
lattice, the
expected supremum, over weakly increasing chains of distinct indices in `[-I, I] × [-J, J]` (visited
from the
origin in at most `3(I+J)` unit steps), of `∑ m D_idx 1{D_idx > T}` is at most `C (I + J + 1)/√T`,
`T ≥ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Third-largest values above `T` along weakly increasing chains of groups have expected supremum
`≤ C (I+J+1)/√T` (Part V, Section 6.2). -/
theorem thin_third_largest.{v} (A₀ : ℝ) (hA₀ : 0 ≤ A₀) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : ℤ × ℤ → Ω → ℝ≥0), (∀ k, Measurable (Y k)) → iIndepFun Y P →
        (∀ k, ∫⁻ ω, (Y k ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal A₀) →
        ∀ G : ℤ × ℤ → Set (ℤ × ℤ), (Pairwise fun idx idx' => Disjoint (G idx) (G idx')) →
        (∀ idx, (G idx).Finite ∧ (G idx).ncard ≤ m) →
        ∀ (I J : ℕ) (T : ℝ), 1 ≤ T →
          ∫⁻ ω, ⨆ (ch : List (ℤ × ℤ))
              (_ : ch.Nodup ∧ ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
                ∀ idx ∈ ch, |idx.1| ≤ (I : ℤ) ∧ |idx.2| ≤ (J : ℤ)),
              (ch.map fun idx =>
                (m : ℝ≥0∞) * (Set.Ioi (ENNReal.ofReal T)).indicator id
                  (⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ G idx ∧ s.card = 3),
                    ⨅ k ∈ s, (Y k ω : ℝ≥0∞))).sum ∂P ≤
            ENNReal.ofReal (C * (((I : ℝ) + J) + 1) / Real.sqrt T) := by
  exact ThinThirdLargestAux.thin_third_largest_aux A₀ hA₀ m hm

end AhlbergHoffman.Strict.Improvement
