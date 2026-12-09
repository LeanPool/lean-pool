/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PointwiseBirkhoff.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_birkhoffErgodicTheorem'.{u_2} :
    ∀ {α : Type u_2} [_msα : MeasurableSpace α] (μ : MeasureTheory.Measure α) {f : α → α}
      [_hμ : MeasureTheory.IsProbabilityMeasure μ] {Φ : α → ℝ},
      MeasureTheory.MeasurePreserving f μ μ →
        MeasureTheory.Integrable Φ μ →
          ∀ᵐ (x : α) ∂μ,
            Filter.Tendsto (fun (x_1 : ℕ) ↦ birkhoffAverage ℝ f Φ x_1 x) Filter.atTop
              (nhds (LeanPool.PointwiseBirkhoff.invCondexp μ f Φ x)) :=
  _root_.LeanPool.PointwiseBirkhoff.birkhoffErgodicTheorem'
