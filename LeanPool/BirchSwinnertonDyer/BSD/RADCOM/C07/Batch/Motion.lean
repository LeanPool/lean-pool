/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Tasks
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Movement
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.CoreProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Assemble

/-!
# Motion law
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

instance motionLaw : Kit.MotionLaw where
  get k := ⟨k.extern, fun _ _ h => h.timed⟩

end OAI.NumberTheory.BSD.RADCOM.Trials
