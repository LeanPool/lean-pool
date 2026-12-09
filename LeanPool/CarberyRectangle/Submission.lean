/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CarberyRectangle.Bounds
public import LeanPool.CarberyRectangle.Consequences
public import LeanPool.CarberyRectangle.LowerExtremal
public import LeanPool.CarberyRectangle.Upper
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_rectangle_bounds :
    ∃ (C : ℝ),
      0 < C ∧
        ∃ (δ : ℝ),
          0 < δ ∧
            δ ≤ 1 ∧
              ∀ (α : ℝ),
                0 < α →
                  α < δ →
                    α ^ 2 / (2 * Real.log (1 / α) + Real.log (Real.log (1 / α)) + C) ≤
                        Carbery.extremalArea α ∧
                      Carbery.extremalArea α ≤
                        C * α ^ 2 / Real.log (Real.log (Real.log (1 / α))) :=
  _root_.Carbery.rectangle_bounds

public theorem problem_rectangle_log_bound :
    ∀ {E : Set (ℝ × ℝ)},
      MeasureTheory.NullMeasurableSet E MeasureTheory.MeasureSpace.volume →
        E ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 →
          0 <
              ENNReal.toReal
                ((MeasureTheory.MeasureSpace.volume : Set (ℝ × ℝ) → ENNReal) E) →
            0 < Carbery.maxRectangleArea E ∧
              ENNReal.toReal
                    ((MeasureTheory.MeasureSpace.volume : Set (ℝ × ℝ) → ENNReal) E) ^
                  2 ≤
                Carbery.maxRectangleArea E * (Real.log (1 / Carbery.maxRectangleArea E) + 6) :=
  _root_.Carbery.rectangle_log_bound

public theorem problem_upper_open :
    ∀ {α : ℝ},
      0 < α →
        α < Carbery.smallDensity →
          ∃ (E : Set (ℝ × ℝ)),
            IsOpen E ∧
              E ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 ∧
                ENNReal.toReal
                      ((MeasureTheory.MeasureSpace.volume : Set (ℝ × ℝ) → ENNReal) E) =
                    α ∧
                  Carbery.maxRectangleArea E ≤
                    Carbery.rectangleUpperConstant * α ^ 2 /
                      Real.log (Real.log (Real.log (1 / α))) :=
  _root_.Carbery.upper_open

public theorem problem_extremal_ratio_tendsto_zero :
    Filter.Tendsto (fun (α : ℝ) ↦ Carbery.extremalArea α / α ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) :=
  _root_.Carbery.extremal_ratio_tendsto_zero

public theorem problem_not_green_85 :
    ¬∃ c > 0,
        ∀ (A : Set (ℝ × ℝ)),
          IsOpen A →
            A ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 →
              A.Nonempty →
                have α :=
                  ENNReal.toReal
                    ((MeasureTheory.MeasureSpace.volume : Set (ℝ × ℝ) → ENNReal) A);
                ∃ (x₁ : ℝ) (x₂ : ℝ) (y₁ : ℝ) (y₂ : ℝ),
                  {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ A ∧
                    c * α ^ 2 ≤ |x₁ - x₂| * |y₁ - y₂| :=
  _root_.not_green_85
