/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ZhangYeungInequality.Theorem3
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_zhangYeung.{u, u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {S₁ S₂ S₃ S₄ : Type u}
      [MeasurableSpace S₁] [MeasurableSpace S₂]
      [MeasurableSpace S₃] [MeasurableSpace S₄] [Finite S₁] [Finite S₂]
      [Finite S₃] [Finite S₄] [MeasurableSingletonClass S₁] [MeasurableSingletonClass S₂]
      [MeasurableSingletonClass S₃] [MeasurableSingletonClass S₄] {X : Ω → S₁} {Y : Ω → S₂}
      {Z : Ω → S₃} {U : Ω → S₄},
      Measurable X →
        Measurable Y →
          Measurable Z →
            Measurable U →
              ∀ (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
                ZhangYeung.delta Z U X Y μ ≤
                  1 / 2 * (I[X : Y; μ] + I[X : prod Z U; μ] + I[Z : U|X;μ] - I[Z : U|Y;μ]) :=
  _root_.ZhangYeung.zhangYeung
