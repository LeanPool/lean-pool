/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.KD

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

class KDTheory : Prop where
  kd (W : Coh) [W.Here] [W.Scaled] [W.TorComplete] (P : GoodSet) : W.KD P

end OAI.NumberTheory.BSD.RADCOM.Coh
