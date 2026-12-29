/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.UI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Completion.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.KD
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.UI.Pass
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.UI.Cross
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Completion.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.KDProof

/-!
# UI criterion service
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Coh

public instance rfUITheory : RFUITheory where
  criterion := by
    intro ι _ _ U _ W _ V _ _ L lines P X R c h
    have := L.torComplete
    have := KDTheory.kd V P
    exact h.pass lines
  cross := by
    intro _ _ _ _ _ _ _ _ _ L _ _ _ a hy _ hp _ hd _ _ _ lines m hm w
    exact a.cross hy hp hd lines hm w

end OAI.NumberTheory.BSD.RADCOM
