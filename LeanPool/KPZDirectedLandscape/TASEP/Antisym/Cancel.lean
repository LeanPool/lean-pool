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
import LeanPool.KPZDirectedLandscape.TASEP.Antisym.Collisions2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import LeanPool.KPZDirectedLandscape.TASEP.Antisym.Crossing2
import LeanPool.KPZDirectedLandscape.TASEP.Antisym.Crossing3
import LeanPool.KPZDirectedLandscape.TASEP.Antisym.SwapTails2

/-!
# Cancellation on the noninterlacing part of the rectangle

Each summand uses its own earliest failed comparison to choose the two
diagonal tails. The first crossing of the exchanged array chooses the same
tails, so the exchange defines a finite-sum involution.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem sum_relaxed_noninterlacing_eq_zero {N : ℕ} (x : Config N) (L U : ℤ)
    (f : (Fin N → ℤ) → ℝ)
    (hf : ∀ (i j : Fin N), i ≠ j → ∀ z, f (z ∘ Equiv.swap i j) = -f z) :
    (∑ A ∈ rectangleArrays N L U with
      arrayEdge A = x.val ∧ arrayRelaxed A ∧ ¬ arrayInterlaces A, f (arrayTop A)) = 0 := by
  let bad := (rectangleArrays N L U).filter
    (fun A => arrayEdge A = x.val ∧ arrayRelaxed A ∧ ¬ arrayInterlaces A)
  change (∑ A ∈ bad, f (arrayTop A)) = 0
  have hbad {A : ParticleArray N} (hA : A ∈ bad) :
      A ∈ rectangleArrays N L U ∧
        arrayEdge A = x.val ∧ arrayRelaxed A ∧ ¬ arrayInterlaces A :=
    Finset.mem_filter.mp hA
  let site (A : ParticleArray N) (hA : A ∈ bad) : ArrayCrossingSite N :=
    arrayFirstCrossing A (exists_array_fails_at (hbad hA).2.2.1 (hbad hA).2.2.2)
  have hsite (A : ParticleArray N) (hA : A ∈ bad) :
      array_first_crossing_at A (site A hA) :=
    array_first_crossing_at_firstCrossing A _
  let exchange (A : ParticleArray N) (hA : A ∈ bad) : ParticleArray N :=
    arraySwapTails (site A hA) A
  have hexchange (A : ParticleArray N) (hA : A ∈ bad) :
      array_first_crossing_at (exchange A hA) (site A hA) :=
    array_first_crossing_at_arraySwapTails (hbad hA).2.2.1 (hsite A hA)
  have hmem (A : ParticleArray N) (hA : A ∈ bad) : exchange A hA ∈ bad := by
    obtain ⟨hrect, hedge, hrel, _⟩ := hbad hA
    have hanti : StrictAnti (arrayEdge A) := by
      rw [hedge]
      exact x.property
    have hpos := array_crossing_col_pos hanti (hsite A hA).1
    apply Finset.mem_filter.mpr
    refine ⟨mem_rectangleArrays_arraySwapTails _ hrect, ?_, ?_, ?_⟩
    · exact (arrayEdge_arraySwapTails _ A hpos).trans hedge
    · exact arrayRelaxed_arraySwapTails hrel (hsite A hA) hpos
    · intro hi
      exact (not_lt_of_ge (hexchange A hA).1) (hi.2 _ _ _)
  refine Finset.sum_involution exchange (fun A hA => ?_) (fun A hA hn he => ?_)
    hmem (fun A hA => ?_)
  · change f (arrayTop A) + f (arrayTop (arraySwapTails (site A hA) A)) = 0
    rw [arraySwapTails_weight_eq_neg _ A f hf, add_neg_cancel]
  · exact hn (arraySwapTails_weight_eq_zero_of_fixed (site A hA) A f hf he)
  · have hs : site (exchange A hA) (hmem A hA) = site A hA :=
      array_first_crossing_at_unique (hsite (exchange A hA) (hmem A hA)) (hexchange A hA)
    change arraySwapTails (site (exchange A hA) (hmem A hA))
      (arraySwapTails (site A hA) A) = A
    rw [hs]
    exact arraySwapTails_involutive (site A hA) A

end KPZDirectedLandscape.TASEP
