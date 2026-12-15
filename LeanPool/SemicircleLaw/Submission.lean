/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SemicircleLaw.SemicircleDistribution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_integral_semicirclePDFReal_eq_one :
    ∀ (μ : ℝ) {v : NNReal},
      v ≠ 0 →
        (@MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
            MeasureTheory.MeasureSpace.volume fun (x : ℝ) ↦
            LeanPool.SemicircleLaw.semicirclePDFReal μ v x) =
          1 :=
  _root_.LeanPool.SemicircleLaw.integral_semicirclePDFReal_eq_one
