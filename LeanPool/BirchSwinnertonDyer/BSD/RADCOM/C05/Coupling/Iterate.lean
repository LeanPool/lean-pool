/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Iteration
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Unfubini
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Flattening iterated extensions
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet

public instance iteration : Iteration where
  exists_flatten := by
    intro C _ _ _ _ _ _ _ _ _ U _ V
    let z (i j : ℕ) := Encodable.encode (i,j)
    have hz : fubiniOn.Inj z := by
      rintro ⟨_,_⟩ ⟨_,_⟩ h
      cases Encodable.encode_injective h
      rfl
    have : Fact (fubiniOn.Inj z) := ⟨hz⟩
    exact ⟨{
      W := fubiniOn U V z
      free := fubiniOn.free hz
      F := UP.unfubini U V z (fun _ => C)
      injective := (UP.unfubini U V z (fun _ => C)).ob_bijective.injective
      ob X := UP.unfubini_ob (UP.Fits.const _ X)
      arr f := UP.unfubini_arr (UP.FitsArr.const _ f)
    }⟩

end OAI.NumberTheory.BSD.RADCOM.C05
