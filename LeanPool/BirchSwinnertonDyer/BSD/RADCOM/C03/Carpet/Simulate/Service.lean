/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Simulate.Simulation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Simulate.Universal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Builder.WhiskeringService

/-!
# Simulation service
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Carpet

instance simulationTheory : SimulationTheory where
  simulation _ := simulate
  universal := universal

end OAI.NumberTheory.BSD.RADCOM.Carpet
