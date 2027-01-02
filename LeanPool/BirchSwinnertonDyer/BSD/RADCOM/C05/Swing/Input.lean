/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.EnergyInput
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.SystemClosed

/-! Adapter: optimizer properties used in adaptive swing. -/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

public instance energyInput : EnergyInput where
  optimizes {B v L} _ {d} h := by
    intro D hd f
    have g := (h.testPD hd).charge f zero_le_one
    exact ⟨(h.adm_testPD hd).mp ((Deg.adm_charge ..).mp g.adm_opt), g.full, g.opt_cut⟩

end OAI.NumberTheory.BSD.RADCOM.Orchard
