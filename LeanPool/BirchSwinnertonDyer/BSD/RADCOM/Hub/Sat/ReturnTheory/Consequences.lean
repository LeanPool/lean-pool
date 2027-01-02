/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.ReturnTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Return
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Return.Consequences

/-! # Consequences of `ReturnTheory` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
universe u

lemma Monster.torComplete
    (W : Coh) [W.Core] [W.Monster] : W.TorComplete :=
  (ReturnTheory.complete.{0} W).2

lemma Monster.formComplete
    (W : Coh) [W.Core] [W.Monster] : W.FormComplete :=
  (ReturnTheory.complete.{0} W).1

end OAI.NumberTheory.BSD.RADCOM.Coh
