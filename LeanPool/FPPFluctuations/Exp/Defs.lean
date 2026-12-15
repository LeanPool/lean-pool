/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs

/-! # The scale `w(s)` and the growth bound of Proposition `ratio` (growth.tex l.320, l.358) -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Record
open scoped ENNReal


namespace FPPFluctuations.Exp

universe u

/-- `w(s) = (s R(s))^{1/2}` (l.358). Equal to `trialW s (envelope X s) s`. -/
def wScale (X : Setting.{u} 1) (s : ℝ) : ℝ := Real.sqrt (s * envelope X s)

/-- The upper growth bound of Proposition `ratio` (eq. `growth`, l.320) with constant `C`, as a
predicate: the hypothesis of the conditional `*_of_growth` statements. -/
def EnvelopeGrowth (X : Setting.{u} 1) (C : ℝ) : Prop :=
  ∀ s t : ℝ, 1 ≤ s → s ≤ t → envelope X t ≤ C * (t / s) ^ ((7 : ℝ) / 10) * envelope X s

end FPPFluctuations.Exp
