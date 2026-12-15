/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.SetTime

/-! # Condition (S) (growth.tex l.441–445) -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip
open scoped ENNReal


namespace FPPFluctuations.Slab

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The rectangle `[0, s] × [−b, b]` (l.443, l.215). -/
def rectE1 (s b : ℝ) : Set (Pt 1) := {x | 0 ≤ Pt.lon x ∧ Pt.lon x ≤ s ∧ |Strip.trv x| ≤ b}

/-- Condition (S) (l.441–445): for some `s₀, b₀, κ₀ > 0`, with positive (outer) probability the cost
from
`0` to `s₀ e₁` in `[0,s₀] × [−b₀,b₀]` with density `M` on its inner unit boundary layer (AB
  `setTime`)
is strictly below `(1 − κ₀) s₀`. -/
def CondS (X : Setting.{u} 1) (M : ℝ) : Prop :=
  ∃ s₀ b₀ κ₀ : ℝ, 0 < s₀ ∧ 0 < b₀ ∧ 0 < κ₀ ∧
    0 < X.P {ω | X.setTime M (rectE1 s₀ b₀) ω 0 (s₀ • e₁) < (1 - κ₀) * s₀}

end FPPFluctuations.Slab
