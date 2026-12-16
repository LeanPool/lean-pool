/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Direction.Defs

/-! # The flat confinement event (Lemma `flat`, growth.tex l.425–426) -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip
open scoped ENNReal


open FPPFluctuations.Direction

namespace FPPFluctuations.Flat

universe u

/-- The flat confinement failure event (Lemma `flat`, l.425–426): some route within one of `F(a)`
leaves the horizontal tube `|x₂ − a| ≤ b`. -/
def flatEscape (X : Setting.{u} 1) (M n a b : ℝ) : Set X.Ω :=
  {ω | ∃ γ : RectifiableCurve (Pt 1), IsStripRoute M (X.ρ ω) n a 1 γ ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, b < |trv (γ.toFun t) - a|}

end FPPFluctuations.Flat
