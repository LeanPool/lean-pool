/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.BridgeAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Standard
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Proof

/-! # Consequences of `BaseMultAPI` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Tower
open Filter LitMult

variable (T : Tower)
variable {d e : HMat ℕ} {s t : T.A}

lemma adm_baseMult [T.Levels] [T.Bridge]
    (hd : d.Allowed) (hs : s ∈ T.H d) :
    Adm d (T.baseMult d s) :=
  ⟨_, T.good_baseMult hd hs⟩

end OAI.NumberTheory.BSD.RADCOM.Tower
