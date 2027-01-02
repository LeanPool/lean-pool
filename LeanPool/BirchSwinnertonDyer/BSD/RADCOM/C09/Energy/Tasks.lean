/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Statement
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HasOrder

/-!
# Energy tasks
-/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

/-- Theorem interface: a curve with order of vanishing `a` satisfies the ramp law. -/
public class AnalyticInput : Prop where
  ramps {W : Curve} {a : ℕ} : HasOrder W a → RampLaw W.tr a

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
