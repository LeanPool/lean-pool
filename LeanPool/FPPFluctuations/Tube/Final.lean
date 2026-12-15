/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Tube.Inputs
import LeanPool.FPPFluctuations.Tube.Main
import LeanPool.FPPFluctuations.Tube.Corollary
import LeanPool.FPPFluctuations.Cells.Main
import LeanPool.FPPFluctuations.Cells.Rect

/-! # Lemma `tube` and its corollary at a trial scale (growth.tex l.234–250)

Assembly of the conditional theorems of `Tube/Main.lean` and `Tube/Corollary.lean` with the cell and
rectangle
estimates of Lemma `cells` (`Cells/Main.lean`, `Cells/Rect.lean`). -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory
open FPPFluctuations.Strip FPPFluctuations.Cells FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.Tube

universe u

/-- Lemma `tube` (l.234–250). -/
theorem tube_of_trialScale (m M : ℝ) : ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 1 → ∃ C c₀ ε₀ L₀ : ℝ, 0 < c₀ ∧
  0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ s : ℝ, c₁ * L ≤ s → s ≤ L → ∀ t₀ y₀ y₁ H : ℝ, |y₁ - y₀| ≤ s → 1 ≤ H →
      X.P {ω | ∃ v ∈ vseg t₀ y₀ (trialW L A s), ∃ w ∈ vseg (t₀ + s) y₁ (trialW L A s),
        ∃ γ : RectifiableCurve (Pt 1), IsOneOptimal (X.ρ ω) Set.univ v w γ ∧
          ∃ t ∈ Set.Icc (0 : ℝ) 1, H * trialW L A s <
            Metric.infDist (γ.toFun t) (line[ℝ, Strip.pt t₀ y₀, Strip.pt (t₀ + s) y₁] : Set (Pt
              1))} ≤
      ENNReal.ofReal (C * Real.exp (-c₀ * H ^ 2)) :=
  tube_of_trialScale_of_cells m M (cell_estimate_holds m M) (lintegral_exp_rectDev_of_trialScale m
    M)

/-- Corollary of Lemma `tube` (l.236–240). -/
theorem tube2_of_trialScale (m M : ℝ) :
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 1 → ∃ C c₀ ε₀ L₀ D : ℝ, 0 < c₀ ∧ 0 < D ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ s : ℝ, c₁ * L ≤ s → s ≤ L → ∀ t₀ y₀ y₁ H : ℝ, |y₁ - y₀| ≤ s → 1 ≤ H →
      X.P {ω | ∃ v ∈ vseg t₀ y₀ (trialW L A s), ∃ w ∈ vseg (t₀ + s) y₁ (trialW L A s),
        ∃ γ : RectifiableCurve (Pt 1), IsOneOptimal (X.ρ ω) Set.univ v w γ ∧
          ∃ t ∈ Set.Icc (0 : ℝ) 1, D * s < |Pt.lon (γ.toFun t) - t₀| ∨
            D * (|y₁ - y₀| + H * trialW L A s) < |trv (γ.toFun t) - y₀|} ≤
      ENNReal.ofReal (C * Real.exp (-c₀ * H ^ 2)) :=
  tube2_of_trialScale_of_cells m M (cell_estimate_holds m M) (lintegral_exp_rectDev_of_trialScale m
    M)

end FPPFluctuations.Tube
