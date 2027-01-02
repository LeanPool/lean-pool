/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Translate
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.BuildMix.Seed
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.BuildMix.Reference
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.CoreProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.AxisSetup
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.BuildMix.SeedProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Construction
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.EnergySlope
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.TransferProof

/-! # Assembly of the C13 argument -/

namespace OAI.NumberTheory.BSD.RADCOM.C13
open Mix

public instance stage :
    Stage where
  exists_mix i _ Q R K _ S _ h p cal al := by
    obtain ⟨M,hc,he,ht,copies,hq,ha⟩ := exists_from_spectrum h.sat S cal al
    exact ⟨M,hc,he,ht,copies,Translate.translates i Q R K M h p hq ha⟩

end OAI.NumberTheory.BSD.RADCOM.C13
