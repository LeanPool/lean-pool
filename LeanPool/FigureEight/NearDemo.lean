/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Demo.Closeness
import LeanPool.FigureEight.Certificate.Demo
import LeanPool.FigureEight.ChencinerMontgomery
import Mathlib.Tactic.IntervalCases

/-!
# The figure-eight is close to a published Fourier curve

The figure-eight found by the shooting argument stays within `1/100` of the truncated Fourier
series that Dan Gries' n-body choreography demo draws for it.
-/

@[expose] public section

namespace Fig8C

/-- The kernel-checked demo-comparison certificate: ten demo chunks. -/
theorem dcert : DCert := by
  refine ⟨?_⟩
  intro k hk
  interval_cases k
  · exact demo_chunk_0
  · exact demo_chunk_1
  · exact demo_chunk_2
  · exact demo_chunk_3
  · exact demo_chunk_4
  · exact demo_chunk_5
  · exact demo_chunk_6
  · exact demo_chunk_7
  · exact demo_chunk_8
  · exact demo_chunk_9

end Fig8C

namespace Figure8

/-- There is a figure-eight choreography for three equal masses that stays within `1/100` of the
demo's Fourier curve `demoCurve`, run at the matching speed. -/
theorem figure_eight_near_demo :
    ∃ (x : ℝ → ℂ) (T : ℝ), IsFigureEight 3 x T ∧
      ∀ t : ℝ, ‖x t - demoCurve (2 * Real.pi * t / T)‖ ≤ 1 / 100 :=
  Fig8C.fig8_demo_of_cert Fig8C.cert Fig8C.dcert

end Figure8
