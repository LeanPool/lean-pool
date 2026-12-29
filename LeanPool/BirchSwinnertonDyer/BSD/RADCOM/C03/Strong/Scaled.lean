/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Neutral
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Map
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Transporting scales
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh

public lemma Strong.scaled {W V : Coh} [W.Strict] [V.Strict] [V.Metric]
    (F : W.Strong V) [W.Scaled] : V.Scaled where
  exists_scale t ht := by
    obtain ⟨A,B,f,a,b,r,o,i⟩ := Scaled.exists_scale (W := W) t ht
    refine ⟨_, _, F.c.arr f, F.neutral a, F.neutral b, (F.r A).trans r, ?_, F.c.iso_arrT i⟩
    rwₒ [← F.c.ob_mul, ← F.c.ob_one]
    exact F.c.arr_on o

end OAI.NumberTheory.BSD.RADCOM.Coh
