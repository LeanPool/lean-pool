/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Initial.Plot
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Theory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Initial.Approx
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Initial.Border
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Initial.Tape
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Reg
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Region.Proof

/-! Plotting: construction of data for the initial lifts. -/

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

public instance plotting : Plotting where
  create {T} _ {C} _ _ _ _ _ _ _ _ _ {W} _ _ htri _ hwork hinf _ hη := by
    obtain ⟨t, ht, hle, n, hn, he⟩ := thin_exists hη
    refine ⟨2*n, fun R hR => ?_⟩
    obtain ⟨L, hw, h⟩ := Layout.exists_ready W hR hwork hinf
    exact ⟨L.plot W, hw, ⟨h.space, h.testing, h.design, h.taped⟩,
      h.approx htri ht hle hn he⟩

end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
