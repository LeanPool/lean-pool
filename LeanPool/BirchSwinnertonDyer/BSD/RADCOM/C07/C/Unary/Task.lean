/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Unary.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.LinearDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs

/-!
# Unary rotation task
-/

namespace OAI.NumberTheory.BSD.RADCOM.Rot

/-- Theorem interface for unary rotation: a good test is universal along `W.νη`. -/
public class UnaryTheory : Prop where
  universal {T : Tower} [T.Laws] {W : Coh} [W.Core] [W.Linear KB]
    [W.Dense] [W.Trimmed] [W.Monster] [W.Scaled] {Y : Tests T W.N}
    (h : Y.Good) : Universal W.νη Y.g

end OAI.NumberTheory.BSD.RADCOM.Rot
