/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C15.Align
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Transfer
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.EnergySpec
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Core

/-! # Linear independence of points from the mixed system -/

namespace OAI.NumberTheory.BSD.RADCOM.Mix

/-- Proposition class: for positive `a` and supported mixed systems, there are rational points with
no nontrivial integral relation. -/
public class Independence : Prop where
  independent {T : Tower} {W : Coh} {a : ℕ}
    [T.Laws] [T.Levels] [T.Bridge] [W.Coords]
    (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer] :
    0 < a → M.Supported →
      ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, ∑ i, v i • P i = 0 → v = 0

public section
export Independence (independent)
end

end OAI.NumberTheory.BSD.RADCOM.Mix
