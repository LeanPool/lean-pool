/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Overture
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.FestivalPlan
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Radio.Opening
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Sync.Proof

/-! # Consequences of `Opening`, `Synchronization` -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open Tape

instance festival : FestivalTheorem where
  exists_festival := by
    obtain ⟨C, p, D₀, h⟩ := Opening.start
    refine ⟨C, p, D₀, fun K hK M A hA => ?_⟩
    have := local_finite K A
    let := Fintype.ofFinite (Local K A)
    exact Synchronization.finish hA (h K hK M A hA)

end OAI.NumberTheory.BSD.RADCOM.C02
