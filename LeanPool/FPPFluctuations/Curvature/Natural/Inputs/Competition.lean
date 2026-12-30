/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Switch saving and a common endpoint under usefulness, specialized to the INT slope window. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The planar switch-saving theorem specialized to slopes of absolute value at most three halves.
-/
theorem pow_move_save_input_of_useful_of_inputs
    (h_pow_move_save_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (κ : ℝ) (_hκ : 0 < κ),
        ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
          ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
          ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
          ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
          ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
          |t| ≤ T → |p - deriv (slopeCost μ) t| ≤ η →
          (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
          let f := fun y : ℤ => -p * y + ψ y
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          ∃ L : ℝ × Config 1 → ℝ≥0∞, Measurable L ∧
            (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ ∧
          ∃ B : Set (ℝ × Config 1), MeasurableSet B ∧
            (volume.prod P) B ≤ ENNReal.ofReal ε ∧
            (∀ᵐ lag : ℝ ∂volume,
              ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
                (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
                Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
                (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
                (∀ᵐ ω ∂P, (∀ ξ : Config 1,
                  powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag ≤
                    (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)) ∧
                  ((lag, ω) ∉ B → PowSwitch n (4 * m : ℝ) ω I₁ I₂ g₁ g₂ f lag →
                    ENNReal.ofReal p₀ ≤ P {ξ |
                      powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag + 2 ≤
                        (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
      ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
      |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∃ L : ℝ × Config 1 → ℝ≥0∞, Measurable L ∧
        (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ ∧
      ∃ B : Set (ℝ × Config 1), MeasurableSet B ∧
        (volume.prod P) B ≤ ENNReal.ofReal ε ∧
        (∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
            (∀ᵐ ω ∂P, (∀ ξ : Config 1,
              powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag ≤
                (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)) ∧
              ((lag, ω) ∉ B → PowSwitch n (4 * m : ℝ) ω I₁ I₂ g₁ g₂ f lag →
                ENNReal.ofReal p₀ ≤ P {ξ |
                  powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag + 2 ≤
                    (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))) := by
  exact h_pow_move_save_of_useful F hU P hP μ hμ (3 / 2) κ hκ

/-- The planar common-endpoint theorem specialized to slopes of absolute value at most three halves.
-/
theorem pow_common_endpoint_input_of_useful_of_inputs
    (h_pow_common_endpoint_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
          ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
          Tendsto (fun n => w n / n) atTop (𝓝 0) →
          (∀ᶠ n in atTop, |t n| ≤ T ∧ (n : ℝ) ^ c₀ ≤ w n ∧
            |p n| ≤ μ.val (pt2 0 1) - 4 * κ ∧
            (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
            |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
            i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
            (∀ u : ℝ, |u| ≤ w n / (2 * n) →
              |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
          Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
            let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
              lam n * |(y : ℝ) - a n|
            ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
              powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
            ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
              powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
      ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
      Tendsto (fun n => w n / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
        |p n| ≤ μ.val (pt2 0 1) - 4 * κ ∧
        (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
        |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
        i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
        (∀ u : ℝ, |u| ≤ w n / (2 * n) →
          |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
      Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
        let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
          lam n * |(y : ℝ) - a n|
        ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
          powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
        ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
          powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0) := by
  exact h_pow_common_endpoint_of_useful F hU P hP μ hμ (3 / 2) κ hκ

end FPPCurvature
