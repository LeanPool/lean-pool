/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Limit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Generic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Diagram.Linear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.SquareLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Linearity of the limit RF functor -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open Sheet

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V : Coh} [W.Here] [V.Here]
variable (L : Limit U (fun _ => W) V)
variable (P : GoodSet) [W.RRegular P] [V.RRegular P] [L.RFRegular P]
variable {K : Type*} [Field K]
variable [W.C.Linear K] [W.G.Linear K] [W.η.Linear K]
variable [V.C.Linear K] [V.G.Linear K] [V.η.Linear K] [L.g.Linear K]

instance : (L.rf P).Linear K := by
  have := V.reflects_gv P (i := .tape 1) (by simp)
  exact (L.rfSquare P (.tape 1)).linear K

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
