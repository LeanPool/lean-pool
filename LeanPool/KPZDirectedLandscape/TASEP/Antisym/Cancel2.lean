/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints2
public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Basic
import LeanPool.KPZDirectedLandscape.TASEP.Antisym.Cancel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Probability.ConditionalProbability

/-!
# Finite-rectangle antisymmetric cancellation

The finite-window version of BFPS Lemma 3.3 follows by splitting the
relaxed sum according to interlacing.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem sum_interlacing_eq_sum_relaxed {N : ℕ} (x : Config N) (L U : ℤ)
    (f : (Fin N → ℤ) → ℝ)
    (hf : ∀ (i j : Fin N), i ≠ j → ∀ z, f (z ∘ Equiv.swap i j) = -f z) :
    (∑ A ∈ rectangleArrays N L U with arrayEdge A = x.val ∧ arrayInterlaces A,
      f (arrayTop A)) =
      ∑ A ∈ rectangleArrays N L U with arrayEdge A = x.val ∧ arrayRelaxed A,
        f (arrayTop A) := by
  let relaxed := (rectangleArrays N L U).filter
    (fun A => arrayEdge A = x.val ∧ arrayRelaxed A)
  have hgood : relaxed.filter arrayInterlaces =
      (rectangleArrays N L U).filter (fun A => arrayEdge A = x.val ∧ arrayInterlaces A) := by
    ext A
    simp only [relaxed, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hrect, hedge, _⟩, hi⟩
      exact ⟨hrect, hedge, hi⟩
    · rintro ⟨hrect, hedge, hi⟩
      exact ⟨⟨hrect, hedge, hi.1⟩, hi⟩
  have hbad : relaxed.filter (fun A => ¬ arrayInterlaces A) =
      (rectangleArrays N L U).filter
        (fun A => arrayEdge A = x.val ∧ arrayRelaxed A ∧ ¬ arrayInterlaces A) := by
    ext A
    simp only [relaxed, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hrect, hedge, hrel⟩, hi⟩
      exact ⟨hrect, hedge, hrel, hi⟩
    · rintro ⟨hrect, hedge, hrel, hi⟩
      exact ⟨⟨hrect, hedge, hrel⟩, hi⟩
  have hsum := Finset.sum_filter_add_sum_filter_not relaxed arrayInterlaces (fun A => f (arrayTop
    A))
  rw [hgood, hbad, sum_relaxed_noninterlacing_eq_zero x L U f hf, add_zero] at hsum
  exact hsum

end KPZDirectedLandscape.TASEP
