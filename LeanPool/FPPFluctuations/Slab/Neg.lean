/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Slab.Main
import LeanPool.FPPFluctuations.Direction.Main


/-! # Corollary `slab` conditional on Lemma `negative`: assembly with Lemma `direction` -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip FPPFluctuations.Record
open FPPFluctuations.Exp FPPFluctuations.Direction
open scoped ENNReal

namespace FPPFluctuations.Slab

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- Corollary `slab` conditional on the conclusion of Lemma `negative` (eq. `neg`, l.98–101). -/
theorem slab_of_neg (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L}) :
    ∃ B₁ c₁ p₁ s₀ : ℝ, 0 < B₁ ∧ 0 < c₁ ∧ 0 < p₁ ∧ ∀ s : ℝ, s₀ ≤ s → IsRecord X s →
      ∃ E : Set X.Ω, MeasurableSet[X.info (rectE1 s (B₁ * wScale X s))] E ∧
        ENNReal.ofReal p₁ ≤ X.P E ∧
        ∀ᵐ ω ∂X.P, ω ∈ E →
          X.setTime M (rectE1 s (B₁ * wScale X s)) ω 0 (s • e₁) ≤ s - c₁ * envelope X s :=
  slab_of_neg_of_dir m M X hnorm hm hX hneg (Direction.measure_freeRoute_not_cone m M X hnorm hm hX)

end FPPFluctuations.Slab
