/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Wing
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Grade
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Cross
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Product
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Tensor
import Mathlib.Tactic.LinearCombination
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Geometry
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Forcing
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Forcing.Consequences

/-! # Consequences of `ForceTheory` -/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Zonal] {E : Curve} (D : Duo W E)
  {X X' Y Y' : W.G.Cut} {u v : ℝ} {P : E.Point KB}

instance provideDuo : DuoTheory where
  result D hu hb := by
    obtain ⟨ρ,g⟩ := D.geometry hu hb
    simpa only [Result, D.flag_zero, D.rect_eq] using
      estimate g (ForceTheory.forces D) (fun _ => True)

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo
