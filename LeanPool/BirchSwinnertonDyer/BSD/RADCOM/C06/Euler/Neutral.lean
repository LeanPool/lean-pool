/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral

/-!
# Tests from the neutral category
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tests

variable {T : Tower} {W : Coh} (Y : Tests T W.N)

/-- Tests in the coherent sheet. -/
def c : Tests T W.C := Y.push W.NIncl

/-- Tests in the generic fiber. -/
def g : Tests T W.G := Y.c.push W.η

lemma g_eq_push : Y.g = Y.push W.νη := rfl

end OAI.NumberTheory.BSD.RADCOM.Tests
