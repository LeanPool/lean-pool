/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTransfer
import LeanPool.FPPFluctuations.Lattice.PowGain
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Finishing
import LeanPool.FPPFluctuations.Lattice.PowSave.Finishing

/-! Unconditional exports for POW-GAIN. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem pow_pin_gain_of_contactBound_of_predictableCopy
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ a : ℝ) (hκ : 0 < κ)
    (ha : (0 < a ∧ a < 1) ∨ a = 200)
    (hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))))
    (hcopy : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P) :
    ∃ eta c : ℝ, 0 < eta ∧ eta ≤ κ ∧ 0 < c ∧
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
      (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
      ∀ c₀ : ℝ, 0 < c₀ → ∀ (t w lam H : ℕ → ℝ) (i j y₀ : ℕ → ℤ),
      Tendsto (fun n => w n / n) atTop (𝓝 0) →
      Tendsto (fun n => H n / w n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
        |deriv (slopeCost μ) (t n)| ≤ μ.val (pt2 0 1) - 4 * κ ∧
        |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
        w n / 100 ≤ (j n : ℝ) - i n ∧ |(y₀ n : ℝ) - n * t n| ≤ w n / 8 ∧
        (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ eta ∧
        10 ≤ H n ∧ PowSlowWindow n (t n) (w n) μ) →
      (∀ᶠ n in atTop,
        let D := fun ω => (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) (i n) (y₀ n)
          ω).toReal -
          (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) (j n) (y₀ n) ω).toReal
        (3 / 4 : ℝ≥0∞) ≤ P {ω | |D ω| ≤ H n - 3}) →
      ∀ᶠ n in atTop,
        let m := (powMovement a movementParameter n : ℤ)
        let cost := fun k y ω => (powPinCost μ n (t n) (deriv (slopeCost μ) (t n)) (lam n) k y
          ω).toReal
        (∫ ω, powHuber (H n) (cost (i n - m) (y₀ n - m) ω - cost (j n) (y₀ n) ω) ∂P) ≥
          (∫ ω, powHuber (H n) (cost (i n) (y₀ n) ω - cost (j n) (y₀ n) ω) ∂P) + c := by
  exact pow_pin_gain_of_contactBound_of_predictableCopy_of_inputs
    @pow_common_endpoint_of_atom_lt_half @pow_move_save_of_regularContact_of_predictableCopy F hexp
    hatom P hP μ hμ κ a hκ ha hcontact hcopy

end FPPLattice
