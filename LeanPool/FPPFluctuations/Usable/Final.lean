/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.Usable.Main
import LeanPool.FPPFluctuations.Usable.Regular

/-!
# Lemma `usable` (growth.tex l.723–727), conditional only on (neg) and (growth)

Assembly of the USABLE-d glue with the regularity theorem of USABLE-b.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open FPPFluctuations.Strip FPPFluctuations.Gate FPPFluctuations.Record FPPFluctuations.Shift
  FPPFluctuations.Exp FPPFluctuations.Slab FPPFluctuations.BoundJ
open scoped ENNReal Topology

namespace FPPFluctuations.Usable

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- Glue (no packet): Lemma `usable` from `fresh`, conditional on the two ARR statements. -/
theorem usable_of_neg_of_growth (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M)
    (hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L})
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C) :
    ∃ c₁ p₁ : ℝ, 0 < c₁ ∧ 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ B₂ : ℝ, 1 ≤ B₂ ∧ ∃ P_f : ℝ,
    ∀ g : ℝ, 0 < g → g ≤ c₁ → ∀ K : ℝ, 0 ≤ K → ∀ P : ℝ, P_f ≤ P →
    ∀ Λ : ℝ, 1 ≤ Λ → ∀ δ : ℝ, 0 < δ → ∀ c_I : ℝ, 0 < c_I →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
    ∀ I : Finset ℝ, IsSelected X h I → c_I * Real.log h ≤ I.card →
    ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
      ∃ 𝒳 : Set X.Ω, MeasurableSet[X.info (closedBall (label p) (h ^ (5000 : ℝ)))] 𝒳 ∧
        X.P 𝒳 ≤ ENNReal.ofReal (Real.exp (-(c₀ * Real.log h ^ 2))) ∧
        ∀ᵐ ω ∂X.P, ω ∉ 𝒳 → ∃ s ∈ I,
          Regular (frameOf X hm hX n a b hn hab ω) (label p) Λ (unitsK A h * s) δ
            (unitsK A h * envelope X s) ∧
          ∀ θσ ∈ gateCands (unitsK A h * s),
            FreshTest X hm hX n a b hn hab p θσ.1 θσ.2 K P (unitsK A h * s)
              (unitsK A h * envelope X s) g B₂ p₁ (unitsK A h) ω :=
  usable_of_neg_of_growth_of_regular_of_annTests_of_growth m M X hnorm hm hX hS hneg hgrowth
    regular_of_annTests_of_growth

end FPPFluctuations.Usable
