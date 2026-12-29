/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Pipeline
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Plan
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Services
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Compare
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.Threshold
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Variation.CellEnergy

/-! Conclusion of the variation theorem in a cell. -/

namespace OAI.NumberTheory.BSD.RADCOM.Variation
universe u

public theorem variational (kb : KnotTheorem.{u}) [Energy.AdvancedEI.{u}] :
    Variational.{u} := by
  intro L D _ _ _ c β e hb hf he hd
  exact ⟨Energy.AdvancedEI.threshold (hb.system hf) (β.qe_symm he)
          (Cell.threshold kb hb hf he hd),
    fun _ => Cell.compare kb hb hf hd⟩

end OAI.NumberTheory.BSD.RADCOM.Variation
