/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
public import LeanPool.FPPFluctuations.Record.Defs

/-! # Cell and rectangle estimates used for confinement -/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory
open FPPFluctuations.Cells FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.Tube

universe u

/-- The vertical-cell exponential moment from the pinned draft, lines 195–200 and
229–230, in the trial-scale form of CELL-3. -/
def cellEstimate (m M : ℝ) : Prop :=
  ∀ B lam c₁ : ℝ, 0 < B → 0 < lam → 0 < c₁ → c₁ ≤ 1 →
    ∃ C ε₀ L₀ : ℝ, 0 < ε₀ ∧ ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ),
    L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ s : ℝ, c₁ * L ≤ s → s ≤ L → ∀ t₀ y₀ y₁ ℓ₀ ℓ₁ : ℝ,
      ℓ₀ ≤ trialW L A s → ℓ₁ ≤ trialW L A s → |y₁ - y₀| ≤ B * s →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam *
        cellDev X (vseg t₀ y₀ ℓ₀) (vseg (t₀ + s) y₁ ℓ₁) ω / trialQ L A s))
        ∂X.P ≤ ENNReal.ofReal C

/-- The rectangle exponential moment after rotation, from the pinned draft, lines
195–200, 227–230 and 242–247. The scale is the center separation. The upper ratio
can be any fixed bound, as required for the extended chords. -/
def rectangleEstimate (m M : ℝ) : Prop :=
  ∀ C₀ c₁ c₂ : ℝ, 0 < C₀ → 0 < c₁ → c₁ ≤ c₂ →
    ∃ lam C ε₀ L₀ : ℝ, 0 < lam ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ),
    L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ s : ℝ, c₁ * L ≤ s → s ≤ c₂ * L →
    ∀ (p q : Pt 1) (I J : Set (Pt 1)), dist p q = s →
      IsRectBox I p → IsRectBox J q →
      (∀ x ∈ I, ∀ y ∈ I, dist x y ≤ s / 128) →
      (∀ x ∈ J, ∀ y ∈ J, dist x y ≤ s / 128) →
      (∀ x ∈ I, Metric.infDist x (line[ℝ, p, q] : Set (Pt 1)) ≤ C₀ * trialW L A s) →
      (∀ x ∈ J, Metric.infDist x (line[ℝ, p, q] : Set (Pt 1)) ≤ C₀ * trialW L A s) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * cellDev X I J ω / trialQ L A s))
        ∂X.P ≤ ENNReal.ofReal C

end FPPFluctuations.Tube
