/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.Chain
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.Fil
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# A chain of cuts as a filtration (definition)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.FChain
open Sheet

variable {C : Sheet} [C.Ab] {X : C.Ob}

/-- The canonical filtration (interval presentations and stack) of a chain. -/
def toFil (c : FChain (Set.Iic X.full)) : C.Fil c.ι :=
  Fil.ofCuts X (fun i => c.lo i) (fun i => c.hi i)

@[simp] theorem toFil_base (c : FChain (Set.Iic X.full)) : c.toFil.base = X := rfl

end OAI.NumberTheory.BSD.RADCOM.FChain
