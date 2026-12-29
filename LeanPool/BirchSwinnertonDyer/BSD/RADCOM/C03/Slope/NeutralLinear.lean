/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NarrowLinear

/-! Generic fibre functor on neutrals is linear. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

instance (W : Coh) (K : Type*) [Field K] [W.C.Linear K] [W.G.Linear K] [W.η.Linear K] :
    W.νη.Linear K where
  sca X _ a := Sheet.Map.Linear.sca X.widen (W.η.dom_all _) a

end OAI.NumberTheory.BSD.RADCOM.Coh
