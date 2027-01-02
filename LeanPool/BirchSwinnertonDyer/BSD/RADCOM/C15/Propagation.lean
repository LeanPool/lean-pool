/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C15.Found
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Restore
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Transfer

/-! # Propagation theorem -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

/-- Proposition class: every mixed system with laws, action, energy, transfer and restoration data
propagates. -/
class PropagationThm : Prop where
  propagates {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.Zonal]
    (M : Mix T W a) [M.Laws] [M.Action] [M.Energy] [M.Transfer] [M.Restores] :
    M.Propagates

end OAI.NumberTheory.BSD.RADCOM.Mix
