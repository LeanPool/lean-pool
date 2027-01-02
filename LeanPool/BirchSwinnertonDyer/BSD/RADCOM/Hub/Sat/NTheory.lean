/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Saturation.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Saturation on the neutral category -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Hypothesis class: the neutral category of every monster coherent category is saturated. -/
class NSatTheory : Prop where
  sat (W : Coh) [W.Core] [W.Monster] : W.N.Sat

end OAI.NumberTheory.BSD.RADCOM.Coh
