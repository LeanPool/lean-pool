/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Return
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Spect.Limit

/-! Bridge spectator test limit to saturation returns via constants. -/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter

public instance provideConstSpect : ConstSpect where
  spect L F := by
    intro T P _ _ n D K K' r h
    exact SpectBound.limit (F.link _) (F.link _)
      (K := fun _ => K) (K' := fun _ => K')
      (D := fun _ => D)
      (by rw [← F.link_mul]; exact F.const_cut h.d_le)
      (fun j => F.const_cut (h.k_le j)) (fun j => F.const_cut (h.k'_le j))
      tendsto_const_nhds (.of_forall fun _ => h)

end OAI.NumberTheory.BSD.RADCOM.Coh
