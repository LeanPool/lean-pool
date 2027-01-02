/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Scene
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.CutMass
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.Deterministic

/-! # Consequences of `MassTheorem` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open C11EC

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable (D : Scene S β I)

theorem Scene.Invariant.hasMass {D : Scene S β I} {K} (h : D.Invariant K) :
    D.HasMass K :=
  MassTheorem.holds h

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
