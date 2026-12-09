/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ConcentrationInequalities.FreedmanBernstein
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_subgamma_bernstein_tail.{u_1} :
    ∀ {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω}
      [StandardBorelSpace Ω] {Y : ℕ → Ω → ℝ} {V : ℕ → NNReal} {c : NNReal}
      {ℱ : MeasureTheory.Filtration ℕ mΩ}
      [MeasureTheory.IsZeroOrProbabilityMeasure μ],
      MeasureTheory.StronglyAdapted (β := fun (_i : ℕ) ↦ ℝ) ℱ Y →
        Contrib.Freedman.MeasureSubgammaMGF (Y 0) (V 0) c μ →
          ∀ (n : ℕ),
            (∀ i < n - 1,
                Contrib.Freedman.HasCondSubgammaMGF ((↑ℱ : ℕ → MeasurableSpace Ω) i)
                  (MeasureTheory.Filtration.le ℱ i) (Y (i + 1)) (V (i + 1)) c μ) →
              ∀ {ε : ℝ},
                0 < ∑ i ∈ Finset.range n, V i →
                  0 < c →
                    0 ≤ ε →
                      μ.real {ω : Ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
                        Real.exp
                          (-ε ^ 2 /
                            (2 * ((↑(∑ i ∈ Finset.range n, V i) : ℝ) + (↑c : ℝ) * ε))) :=
  _root_.Contrib.Freedman.subgamma_bernstein_tail
