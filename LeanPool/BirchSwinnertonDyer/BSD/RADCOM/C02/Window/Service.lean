/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stable
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.RescaleCost
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Transverse
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.ResetProof

/-!
# Preservation through the Gaussian lift
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

/-- The `Windows` property of stages is stable and finishable to refined stages. -/
class WindowsService : Prop where
  stable {P : Type} {ν : P → ℝ} :
    Stable (ν := ν) (fun S => S.Windows)
  finishable {P : Type} {ν : P → ℝ} :
    Finishable (ν := ν) (fun S => S.Windows) Stage.Refined

end OAI.NumberTheory.BSD.RADCOM.C02
