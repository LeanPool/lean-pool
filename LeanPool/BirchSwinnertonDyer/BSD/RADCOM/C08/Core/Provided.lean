/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Theory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.ActionRules
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Atlas
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Audit
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Focus
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Fuse
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Gain
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Internal
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Kernels
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Passage

/-!
# The core theory
-/

namespace OAI.NumberTheory.BSD.RADCOM.C08

public instance coreTheory_provided : CoreTheory :=
  C08.CoreTasks.coreTheory Rotor.atlas_task Rotor.passage_provider Rotor.audit_task actionTask
    Rotor.FusionProof.provide Rotor.KernelProof.provide Rotor.GainProof.provide
    C08.CoreTasks.focus

end OAI.NumberTheory.BSD.RADCOM.C08
