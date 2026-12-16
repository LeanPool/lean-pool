/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Convex.Certificate
import LeanPool.FigureEight.Certificate.Curvature
import LeanPool.FigureEight.ChencinerMontgomery
import Mathlib.Tactic.IntervalCases

/-!
# Convex lobes of the figure-eight

The figure-eight found by the shooting argument has convex lobes: the curvature certificate
shows the curvature has one sign along the lobe, and a planar argument turns that into
convexity.
-/

@[expose] public section

namespace Fig8C

/-- The kernel-checked curvature certificate: ten curvature chunks. -/
theorem ccert : CCert := by
  refine ⟨?_⟩
  intro k hk
  interval_cases k
  · exact curv_chunk_0
  · exact curv_chunk_1
  · exact curv_chunk_2
  · exact curv_chunk_3
  · exact curv_chunk_4
  · exact curv_chunk_5
  · exact curv_chunk_6
  · exact curv_chunk_7
  · exact curv_chunk_8
  · exact curv_chunk_9

end Fig8C

namespace Figure8

/-- The shooting construction gives a figure-eight choreography whose right lobe
`x '' [0, T/2]` is the boundary of a convex set with nonempty interior.
Fujiwara–Montgomery (2005, Theorem 1) prove the corresponding convexity result for the
variational orbit. -/
theorem figure_eight_convex_lobes :
    ∃ x T, IsFigureEight 3 x T ∧
      ∃ K : Set ℂ, Convex ℝ K ∧ (interior K).Nonempty ∧ frontier K = x '' Set.Icc 0 (T / 2) :=
  Fig8C.fig8_convex_of_cert Fig8C.cert Fig8C.ccert

end Figure8
