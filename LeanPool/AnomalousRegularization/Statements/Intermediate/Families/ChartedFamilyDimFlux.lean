/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.Families.ChartedFamilySlowFlux

/-! The dimensional flux field. -/

@[expose] public noncomputable section

open Homogenization AVRegularity.Sobolev

namespace AVRegularity

namespace ChartedFamily

variable {ι : Type*} {h : ι → Type*} [∀ i, NormedAddCommGroup (h i)] [∀ i, NormedSpace ℝ (h i)]
  {D : ℕ} {P : Type*} {Ctx : P → Type*}

/-- The dimensional flux field `𝔞[p,c,γ,d,I](t, Y, z) = ν e^{d-2} a♭(t, Y/E, z)`. -/
def dimFlux (F : ChartedFamily ι h D P Ctx) (ν e E : ℝ) (p : P) (c : Ctx p) (v u : ι)
    (γ : F.Γ v u) (d : ℕ) (I : DerivativeWord2 (d - 1)) : ℝ → Vec 2 → Vec 2 → Vec 2 :=
  fun t Y z => (ν * e ^ (d - 2)) • F.slowFlux E p c v u γ d I t Y z

end ChartedFamily

end AVRegularity
