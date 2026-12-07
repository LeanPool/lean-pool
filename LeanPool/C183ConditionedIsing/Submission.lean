/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C183ConditionedIsing.Equation14
public import LeanPool.C183ConditionedIsing.Theorem2
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_actual_conditioned_strict_odds_gaussian :
    ∀ {J t K ρ ℓ : ℝ},
      0 < t →
        t < J →
          ∀ (β : ℕ → ℝ) (p : ℕ → (↑unitInterval : Type)),
            Filter.Tendsto β Filter.atTop Filter.atTop →
              (∀ᶠ (L : ℕ) in Filter.atTop, Real.log (↑L : ℝ) ≤ K * β L) →
                (∀ᶠ (L : ℕ) in Filter.atTop, 4 * ⌈β L ^ 2⌉₊ < L) →
                  (∀ᶠ (L : ℕ) in Filter.atTop, 0 < (↑(p L) : ℝ) ∧ (↑(p L) : ℝ) < 1) →
                    Filter.Tendsto (fun (L : ℕ) ↦ C183Inference.meanSign (p L) * √(↑L : ℝ))
                        Filter.atTop (nhds ρ) →
                      Filter.Tendsto
                          (fun (L : ℕ) ↦ (↑L : ℝ) * C183OddsResidual.sideQuantum β J t L)
                          Filter.atTop (nhds ℓ) →
                        ∀ (f : BoundedContinuousFunction ℝ ℝ),
                          Filter.Tendsto
                            (fun (n : ℕ) ↦
                              C183Inference.E (A := C183Gradient.Site (n + 3)) (p (n + 3)) fun w ↦
                                |C183OddsResidual.strictTest (p (n + 3)) (β (n + 3)) J t w
                                      (⇑f : ℝ → ℝ) -
                                    ∫ (x : ℝ),
                                      (f : ℝ → ℝ)
                                        x ∂(↑(C183Centered.residualGaussian ρ ℓ) :
                                        MeasureTheory.Measure ℝ)|)
                            Filter.atTop (nhds 0) :=
  _root_.C183OddsResidualReview.actual_conditioned_strict_odds_gaussian

public theorem problem_native_varying_bias_strict_gibbs_gaussian :
    ∀ {J t K s : ℝ},
      0 < t →
        t < J →
          0 < s →
            ∀ (p : ℝ → (↑unitInterval : Type)) (Lβ : ℝ → ℕ),
              (∀ᶠ (β : ℝ) in Filter.atTop, 4 ≤ Lβ β ∧ Real.log (↑(Lβ β) : ℝ) ≤ K * β) →
                Filter.Tendsto Lβ Filter.atTop Filter.atTop →
                  (∀ᶠ (β : ℝ) in Filter.atTop, 2 * ⌈β ^ 2⌉₊ < Lβ β) →
                    Filter.Tendsto
                        (fun (β : ℝ) ↦
                          C183Theorem2Model.C183BiasStrict.currentScale (p β) β J t (Lβ β))
                        Filter.atTop (nhds s) →
                      Filter.Tendsto
                        (fun (β : ℝ) ↦
                          C183Theorem2Model.C183BiasStrict.nativeStrictOddsLaw (p β) β J t (Lβ β))
                        Filter.atTop (nhds (C183BiasTriangularReview.gaussianAtCriticalScale s)) :=
  _root_.C183BiasTriangularReview.native_varying_bias_strict_gibbs_gaussian

public theorem problem_native_strict_rare_gibbs_skellam :
    ∀ {J t K τ : ℝ},
      0 < t →
        t < J →
          0 < τ →
            ∀ (p : ℝ → (↑unitInterval : Type)) (Lβ : ℝ → ℕ),
              (∀ᶠ (β : ℝ) in Filter.atTop, 4 ≤ Lβ β ∧ Real.log (↑(Lβ β) : ℝ) ≤ K * β) →
                Filter.Tendsto Lβ Filter.atTop Filter.atTop →
                  (∀ᶠ (β : ℝ) in Filter.atTop, 2 * ⌈β ^ 2⌉₊ < Lβ β) →
                    Filter.Tendsto (fun (β : ℝ) ↦ (↑(p β) : ℝ)) Filter.atTop (nhds 0) →
                      Filter.Tendsto
                          (fun (β : ℝ) ↦ HPow.hPow (α := ℝ) (↑(Lβ β) : ℝ) 2 * (↑(p β) : ℝ) ^ 3)
                          Filter.atTop (nhds τ) →
                        Filter.Tendsto
                          (fun (β : ℝ) ↦
                            C183Theorem2Model.C183RareStrict.nativeStrictRareLaw (p β) β J t
                              (Lβ β))
                          Filter.atTop
                          (nhds (C183Theorem2Model.C183Rare.signedPoissonLaw (2 * τ).toNNReal)) :=
  _root_.C183RareStrictReview.native_strict_rare_gibbs_skellam
