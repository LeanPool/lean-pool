/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FormalLearningTheory.Theorem.Online
public import LeanPool.FormalLearningTheory.Theorem.PAC
public import LeanPool.FormalLearningTheory.Theorem.Separation
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_fundamental_theorem.{u} :
    ∀ (X : Type u) [MeasurableSpace X] [MeasurableSingletonClass X]
      (C : ConceptClass X Bool) [MeasurableConceptClass X C],
      (PACLearnable X C ↔ VCDim X C < ⊤) ∧
        (VCDim X C < ⊤ ↔
            ∃ (k : ℕ) (cs : CompressionSchemeWithInfo0 X Bool C),
              CompressionSchemeWithInfo.size cs = k) ∧
          (VCDim X C < ⊤ ↔
              ∀ ε > 0,
                ∃ (m₀ : ℕ),
                  ∀ (D : MeasureTheory.Measure X),
                    MeasureTheory.IsProbabilityMeasure D →
                      ∀ m ≥ m₀, RademacherComplexity X C D m < ε) ∧
            (PACLearnable X C →
                ∃ (L : BatchLearner X Bool) (mf : ℝ → ℝ → ℕ),
                  (∀ (ε δ : ℝ),
                      0 < ε →
                        0 < δ →
                          ∀ (D : MeasureTheory.Measure X),
                            MeasureTheory.IsProbabilityMeasure D →
                              ∀ c ∈ C,
                                ((MeasureTheory.Measure.pi (α := fun (_x : Fin (mf ε δ)) ↦ X)
                                          fun (_x : Fin (mf ε δ)) ↦ D :
                                        MeasureTheory.Measure (Fin (mf ε δ) → X)) :
                                      Set (Fin (mf ε δ) → X) → ENNReal)
                                    {xs : Fin (mf ε δ) → X |
                                      (D : Set X → ENNReal)
                                          {x : X |
                                            L.learn (m := mf ε δ)
                                                (fun (i : Fin (mf ε δ)) ↦ (xs i, c (xs i))) x ≠
                                              c x} ≤
                                        ENNReal.ofReal ε} ≥
                                  ENNReal.ofReal (1 - δ)) ∧
                    (∀ (ε δ : ℝ), 0 < ε → 0 < δ → SampleComplexity X C ε δ ≤ mf ε δ) ∧
                      ∀ (d : ℕ),
                        VCDim X C = (↑d : WithTop ℕ) →
                          ∀ (ε δ : ℝ),
                            0 < ε →
                              ε ≤ 1 / 4 →
                                0 < δ →
                                  δ ≤ 1 →
                                    δ ≤ 1 / 7 →
                                      1 ≤ d →
                                        ⌈((↑d : ℝ) - 1) / 2⌉₊ ≤ SampleComplexity X C ε δ ∧
                                          ⌈((↑d : ℝ) - 1) / 2⌉₊ ≤ mf ε δ) ∧
              (VCDim X C < ⊤ ↔
                ∃ (d : ℕ),
                  ∀ (m : ℕ),
                    d ≤ m → GrowthFunction X C m ≤ ∑ i ∈ Finset.range (d + 1), m.choose i) :=
  _root_.fundamental_theorem

public theorem problem_littlestone_characterization :
    ∀ (X : Type) (C : ConceptClass X Bool), OnlineLearnable X Bool C ↔ LittlestoneDim X C < ⊤ :=
  _root_.littlestone_characterization

public theorem problem_pac_not_implies_online :
    ∃ (X : Type) (_x : MeasurableSpace X) (C : ConceptClass X Bool),
      PACLearnable X C ∧ ¬OnlineLearnable X Bool C :=
  _root_.pac_not_implies_online
