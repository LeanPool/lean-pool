/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Press
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Sane
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Concrete
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Factory
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Factory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Moment.Provided
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Foundry

/-! # Consequences of `Factory` -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Print
open Stamp Moment

public instance printers : Goal where
  realize {I} _ _ _ _ _ S _ _ r := by
    obtain ⟨T⟩ := table_exists S
    obtain ⟨_, h⟩ := Factory.press r T
    exact h.realize

namespace Factory

open Layout OAI.NumberTheory.HeckeWeil.G PP
open scoped ENNReal

variable {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
    {S : Setup K I} {D : Decor τ} {s : Spec S} {r : Ribbon s D}
    {F : Printer S D} [F.Ink] {G : F.table.Bond D} {A B : Rows I}

variable (t : F.Tested r) (H : Table.Press r G)

variable (F)

variable {F}

include t H
end Factory

public instance saneGoal : SaneGoal where
  sane {I} _ _ _ _ _ _ _ _ F r _ t := by
    obtain ⟨_, h⟩ := Factory.press r F.table
    exact Factory.sane t h

end OAI.NumberTheory.BSD.RADCOM.Print
