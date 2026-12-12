/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AgreeToDisagree.AgreeToDisagree
public import LeanPool.AgreeToDisagree.AgreeToDisagreeBeliefs
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_agreeToDisagree.{u_2} :
    ∀ {Ω : Type u_2} [MeasurableSpace Ω] {μ₁ μ₂ : MeasureTheory.Measure Ω}
      [MeasureTheory.IsProbabilityMeasure μ₁] [MeasureTheory.IsProbabilityMeasure μ₂]
      {P₁ P₂ : AgreeToDisagree.Partition Ω},
      P₁.Measurable →
        P₂.Measurable →
          (∀ s ∈ P₁, (μ₁ : Set Ω → ENNReal) s > 0) →
            (∀ s ∈ P₂, (μ₂ : Set Ω → ENNReal) s > 0) →
              ∀ {E : Set Ω},
                MeasurableSet E →
                  ∀ (ω : Ω) {p₁ p₂ : ENNReal},
                    (P₁ ⊔ P₂).class ω ⊆
                        {ω' : Ω |
                          P₁.probabilityAt μ₁ E ω' = p₁ ∧ P₂.probabilityAt μ₂ E ω' = p₂} →
                      (P₁ ⊔ P₂).probabilityAt μ₁ E ω = (P₁ ⊔ P₂).probabilityAt μ₂ E ω →
                        p₁ = p₂ :=
  _root_.AgreeToDisagree.agreeToDisagree

public theorem problem_agreeToDisagree_beliefs.{u_1, u_2} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      [MeasureTheory.IsProbabilityMeasure μ] {ι : Type u_2}
      {P : ι → AgreeToDisagree.Partition Ω},
      (∀ (i : ι), (P i).Measurable) →
        (∀ (i : ι), ∀ s ∈ P i, (μ : Set Ω → ENNReal) s > 0) →
          ∀ {E : Set Ω},
            MeasurableSet E →
              ∀ (ω : Ω) {p : ENNReal},
                0 < p →
                  ∀ {r : ι → ENNReal},
                    AgreeToDisagree.IsCommonBeliefAt P μ p
                        {ω : Ω | ∀ (i : ι), (P i).probabilityAt μ E ω = r i} ω →
                      ∀ (i j : ι), |(r i).toReal - (r j).toReal| ≤ 2 * (1 - p.toReal) :=
  _root_.AgreeToDisagree.agreeToDisagree_beliefs
