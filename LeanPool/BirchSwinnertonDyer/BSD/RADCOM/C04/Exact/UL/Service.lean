/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.LimitTheory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.UL.Atlas
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Proof.Service

/-!
# RF limit service
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Coh
universe u

public instance rLimitTheory [RFUITheory.{u}] :
    RLimitTheory.{u} where
  regular_limit L lines F _ P _ _ :=
    ⟨⟨Limit.package (P := P) (L.hasCovers F lines)⟩⟩

end OAI.NumberTheory.BSD.RADCOM
