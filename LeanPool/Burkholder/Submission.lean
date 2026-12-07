/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Burkholder.MartingaleTransforms
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_Lp_Burkholder_inequality_martingaleTransform.{u_2} :
    ∀ (p : ENNReal) (Ω : Type u_2) [mΩ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsFiniteMeasure μ] (ℱ : MeasureTheory.Filtration ℕ mΩ) (w f : ℕ → Ω → ℝ),
      1 < p →
        p ≠ ⊤ →
          MeasureTheory.IsStronglyPredictable ℱ w →
            MeasureTheory.Martingale f ℱ μ →
              (∀ (n : ℕ), MeasureTheory.MemLp (f n) p μ) →
                (∀ (n : ℕ), ∀ᵐ (ω : Ω) ∂μ, |w n ω| ≤ 1) →
                  ∀ (n : ℕ),
                    MeasureTheory.eLpNorm (MeasureTheory.martingaleTransform w f n) p μ ≤
                      ENNReal.ofReal (Burkholder.pStar p.toReal - 1) *
                        MeasureTheory.eLpNorm (f n) p μ :=
  _root_.MeasureTheory.Lp_Burkholder_inequality_martingaleTransform
