/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Grade
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Score.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Score.Power
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Score.Column
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Probe

/-!
# Coupled centerings

Relation between the two centerings from the grade label.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] [C.Reg]
variable {β : Beta} {W : C.Ob}

/-- Coupling of centered and uncentered planes with a grade label: grade law, integrality and
shifted degrees. -/
structure CoupledPlane (S : Finset TBin) (cen unc : Plane β W)
    (L : Label W.End GVal) : Prop where
  grade : GradeLabel β S L.law
  integral {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (q x) :
    (L.power I).Integral (cen.probe q x) (W.word I).oneCol
  shifted {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (q x) (A : (W.word I).Col) :
    ((L.power I).column A).Shifted ((cen.probe q x).D A) ((unc.probe q x).D A)
      (fun y => quadM (GVal.wordG y) x)

end OAI.NumberTheory.BSD.RADCOM.C11
