/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GrothendieckBessel
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main.{u_1} :
    ∀ (H : Type u_1) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : ℕ → H),
      GrothendieckBessel.BesselSequenceBoundOne x →
        ∃ (f : ℕ → ℝ → ℂ),
          (∀ (j : ℕ), MeasureTheory.AEStronglyMeasurable (f j) GrothendieckBessel.μ) ∧
            (∀ (j : ℕ), ∀ t ∈ GrothendieckBessel.unitInterval, ‖f j t‖ ≤ 1) ∧
              ∀ (j k : ℕ),
                Inner.inner ℂ (x k) (x j) =
                  @MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                    (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                      GrothendieckBessel.unitInterval)
                    fun (t : ℝ) ↦ f j t * Star.star (f k t) :=
  _root_.GrothendieckBessel.main
