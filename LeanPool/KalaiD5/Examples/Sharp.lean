/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Hanner.Count
public import LeanPool.KalaiD5.Hanner.Standard
public import LeanPool.KalaiD5.Hanner.Structure

/-!
# The bound is attained

The 5-cube `[-1, 1]⁵` is a centrally symmetric polytope in `ℝ⁵` with exactly `243` nonempty faces,
so the hypotheses of `kalai_d5_bound` can be met and the bound `243` cannot be improved.
-/

@[expose] public section

namespace KalaiD5

/-- The 5-cube `[-1, 1]⁵`, built as an iterated product of segments, is a standard Hanner
polytope. -/
theorem exists_stdHanner_five : ∃ H : Set (Fin 5 → ℝ), StdHanner 5 H :=
  ⟨_, .prod (n := 4) (m := 1) (.prod (n := 3) (m := 1) (.prod (n := 2) (m := 1)
    (.prod (n := 1) (m := 1) .interval .interval) .interval) .interval) .interval⟩

/-- **The bound is sharp.** Some centrally symmetric, full-dimensional polytope in `ℝ⁵` has exactly
`243` nonempty faces. -/
theorem exists_polytope_faceCount_eq_two_hundred_forty_three :
    ∃ (P : Set E5) (c : E5), PolytopeSet P ∧ FullDim P ∧ CentralAt c P ∧ faceCount P = 243 := by
  obtain ⟨H, hH⟩ := exists_stdHanner_five
  obtain h := hanner_iff_exists_stdHanner_five.mpr
    ⟨(WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm, H, hH, rfl⟩
  refine ⟨_, 0, h.polytopeSet, h.fullDim, h.centralAt, ?_⟩
  rw [h.faceCount_eq, finrank_euclideanSpace]
  simp

end KalaiD5
