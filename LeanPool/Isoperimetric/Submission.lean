/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Isoperimetric.BrunnMinkowski
public import LeanPool.Isoperimetric.Isoperimetric
public import LeanPool.Isoperimetric.PrekopaLeindler
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_prekopa_leindler :
    ∀ {d : ℕ} {θ : ℝ} {f g h : (Fin (d + 1) → ℝ) → ENNReal},
      PLConditions (d + 1) θ f g h →
        ENNReal.ofReal ((1 - θ) ^ (((↑d : ℝ) + 1) * (1 - θ)) * θ ^ (((↑d : ℝ) + 1) * θ))⁻¹ *
              (∫⁻ (x : Fin (d + 1) → ℝ), f x) ^ (1 - θ) *
            (∫⁻ (x : Fin (d + 1) → ℝ), g x) ^ θ ≤
          ∫⁻ (x : Fin (d + 1) → ℝ), h x :=
  _root_.prekopa_leindler

public theorem problem_brunn_minkowski :
    ∀ {d : ℕ} {A B : Set (Fin (d + 1) → ℝ)},
      A.Nonempty →
        MeasurableSet A →
          B.Nonempty →
            MeasurableSet B →
              MeasurableSet (HAdd.hAdd (self := @instHAdd _ Set.add) A B) →
                HPow.hPow (α := ENNReal)
                      ((MeasureTheory.MeasureSpace.volume : Set (Fin (d + 1) → ℝ) → ENNReal)
                          A :
                        ENNReal)
                      ((↑d : ℝ) + 1)⁻¹ +
                    HPow.hPow (α := ENNReal)
                      ((MeasureTheory.MeasureSpace.volume : Set (Fin (d + 1) → ℝ) → ENNReal)
                          B :
                        ENNReal)
                      ((↑d : ℝ) + 1)⁻¹ ≤
                  HPow.hPow (α := ENNReal)
                    ((MeasureTheory.MeasureSpace.volume : Set (Fin (d + 1) → ℝ) → ENNReal)
                        (HAdd.hAdd (self := @instHAdd _ Set.add) A B) :
                      ENNReal)
                    ((↑d : ℝ) + 1)⁻¹ :=
  _root_.brunn_minkowski

public theorem problem_isoperimetric_inequality :
    ∀ {d : ℕ} {ε : ℝ},
      ε > 0 →
        ∀ {A : Set (EuclideanSpace ℝ (Fin (d + 1)))},
          A.Nonempty →
            MeasurableSet A →
              Ne (α := ENNReal)
                  ((MeasureTheory.MeasureSpace.volume :
                        Set (EuclideanSpace ℝ (Fin (d + 1))) → ENNReal)
                      A :
                    ENNReal)
                  (⊤ : ENNReal) →
                ((↑d : ENNReal) + 1) *
                      HPow.hPow (α := ENNReal)
                        ((MeasureTheory.MeasureSpace.volume :
                              Set (EuclideanSpace ℝ (Fin (d + 1))) → ENNReal)
                            A :
                          ENNReal)
                        (1 - ((↑d : ℝ) + 1)⁻¹) *
                    HPow.hPow (α := ENNReal)
                      ((MeasureTheory.MeasureSpace.volume :
                            Set (EuclideanSpace ℝ (Fin (d + 1))) → ENNReal)
                          (Metric.ball 0 1) :
                        ENNReal)
                      ((↑d : ℝ) + 1)⁻¹ ≤
                  HSub.hSub (α := ENNReal) (β := ENNReal)
                      ((MeasureTheory.MeasureSpace.volume :
                            Set (EuclideanSpace ℝ (Fin (d + 1))) → ENNReal)
                          (HAdd.hAdd (self := @instHAdd _ Set.add) A (Metric.ball 0 ε)) :
                        ENNReal)
                      ((MeasureTheory.MeasureSpace.volume :
                            Set (EuclideanSpace ℝ (Fin (d + 1))) → ENNReal)
                          A :
                        ENNReal) /
                    ENNReal.ofReal ε :=
  _root_.isoperimetric_inequality
