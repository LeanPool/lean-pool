/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
public import LeanPool.FPPFluctuations.Array.Defs
import LeanPool.FPPFluctuations.BoundJ.Close
import LeanPool.FPPFluctuations.BoundJ.Goodint
import LeanPool.FPPFluctuations.BoundJ.Rec
import LeanPool.FPPFluctuations.Final.Flatinc
import LeanPool.FPPFluctuations.Negative.Final
import LeanPool.FPPFluctuations.Ratio.Final
import LeanPool.FPPFluctuations.Shift.Basic

/-! Proposition `boundJ` and the spatial increment estimate of Section 8. -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open scoped ENNReal

namespace FPPFluctuations.BoundJ

universe u

open FPPFluctuations.Array
open Strip Gate Record Shift Exp Slab

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

variable
  (hUsable : ∀ (m M : ℝ) (X : Setting.{u} 1) (_hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (_hS : CondS X M)
    (_hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L})
    (_hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C),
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
              (unitsK A h * envelope X s) g B₂ p₁ (unitsK A h) ω)

include hUsable

/-- **Proposition `boundJ`** (eq. `Jexp`, l.732–737), conditional on the two ARR statements and
USABLE-d.
The closure uses eq. `rec` and the cubic estimate obtained from `Shift.contactMass_le` via
`h(1 + n + h)² ≤ 4(1 + n)²h³`. -/
theorem contactMass_le_rpow_of_neg_of_growth_of_usable_of_neg_of_growth (m M : ℝ) (X : Setting.{u}
1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hS : CondS X M)
    (hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L})
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C) :
    ∃ C h₁ : ℝ, ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ), h₁ ≤ h →
      contactMass X hm hX n a b hn hab h ≤ ENNReal.ofReal (C * h ^ C) := by
  obtain ⟨C₇, c₇, h₂, hc₇, hrec⟩ := contactMass_rec_of_goodint_of_growth m M X hnorm hm hX hS
    (goodint_of_neg_of_growth_of_usable_of_neg_of_growth m M X hnorm hm hX hS hneg hgrowth
      (hUsable m M X hnorm hm hX hS)) hgrowth
  obtain ⟨C, h₁, hclose⟩ := le_rpow_of_rec C₇ c₇ h₂ hc₇
  obtain ⟨C₀, hC₀, hcrude⟩ := Shift.contactMass_le m M
  refine ⟨C, h₁, fun n a b hn hab h hh => ?_⟩
  refine hclose (fun h => contactMass X hm hX n a b hn hab h) (4 * C₀ * (1 + n) ^ 2)
    (fun h hh => hrec n a b hn hab h hh) (fun h hh1 => ?_) h hh
  refine (hcrude X hm hX n a b hn hab h hh1).trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : h ^ (3 : ℝ) = h ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3]
  have hn0 : 0 ≤ n := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hsum : 1 + n + h ≤ (1 + n) * (2 * h) := by nlinarith
  have hsq : (1 + n + h) ^ 2 ≤ ((1 + n) * (2 * h)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hsum 2
  calc C₀ * h * (1 + n + h) ^ 2 ≤ C₀ * h * ((1 + n) * (2 * h)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * C₀ * (1 + n) ^ 2 * h ^ 3 := by ring

/-- The contact-mass bound using the landed ARR results, conditional on USABLE-d. -/
theorem contactMass_le_rpow_of_condS_of_usable_of_neg_of_growth (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M) :
    ∃ C h₁ : ℝ, ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ), h₁ ≤ h →
      contactMass X hm hX n a b hn hab h ≤ ENNReal.ofReal (C * h ^ C) :=
  contactMass_le_rpow_of_neg_of_growth_of_usable_of_neg_of_growth hUsable m M X hnorm hm hX hS
    (Negative.neg_of_record m M X hnorm hm hX) (Ratio.envelope_growth m M X hnorm hm hX)

/-- **FINAL-1b** (SEC4.md §5, eq. `flatinc`): a one-liner from the landed
`Final.integral_sq_flatRV_sub_le_of_boundJ`. -/
theorem integral_sq_flatRV_sub_le_of_condS_of_usable_of_neg_of_growth (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (A : SquareArray X.toNoiseModel) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M) :
    ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ a b : ℝ,
      ∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P ≤ C * (1 + |a - b|) :=
  Final.integral_sq_flatRV_sub_le_of_boundJ m M X A hm hX
    (contactMass_le_rpow_of_condS_of_usable_of_neg_of_growth hUsable m M X hnorm hm hX hS)

end FPPFluctuations.BoundJ
