/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Compare.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Alias.Signature
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Alias.Conclusion
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Hull.Trim

/-! # Consequences of `AliasTheory`, `WeakTrimTheory` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.BSD.RADCOM.Log Filter

variable {W V : Coh} [W.Core] [V.Core]

instance provideTrim : TrimTheory :=
  AliasTheory.trims inferInstance

end OAI.NumberTheory.BSD.RADCOM.Coh
