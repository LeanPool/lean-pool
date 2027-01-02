/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Curve.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.DegDefs

/-! # Definitions for scalar scores -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open C11EC Sheet AG AG.Space OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Linear KB] [C.Length]
  {V : C.Ob} {I Λ : Type} [Fintype I]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)

/-- Finite score at offset zero. -/
def score (H : Line M) (h : ℤ) (S : Finset Γ) (Y : C.Cut) : ℝ :=
  len ((g.curve A x 0 H).via S Y) - h * len Y

/-- Scalar hypograph lower-bound condition. -/
def Lower (Y : C.Cut) (c : ℝ) : Prop :=
  ∀ ⦃H h⦄, IsTwist H h → ∀ S, c ≤ g.score A x H h S Y

/-- Scalar section degree at one integral probe. -/
def delta : Deg C.Cut ℝ where
  Reg Y := Y ≤ V.full ∧ ∃ c, g.Lower A x Y c
  deg Y := sSup {c | g.Lower A x Y c}

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
