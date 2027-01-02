/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Sim
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Translate
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Raw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# The arithmetic guard

A raw system is guarded (relative to a diagram environment and rig)
if there exists a simultaneous realization with pre-grade readiness.
This instantiates the abstraction `Guard` for calibration.

This file: definition only.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Rig
open Sheet C11

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Strict] [D.G.Complete]
  {G : QGroup} {Φ : CoreAction W G}
  {F : W.Strong T} {L : Joint U T D}

/-- The guard holding when there is a simultaneous realization of the raw system that is ready for
the rig. -/
def worldGuard (M : Rig F L Φ) (β : Beta) : Guard D.G where
  Holds {X σ} _ _ w :=
    ∃ (r : Realize G F L (QCol σ)) (v : Vis X),
      r.Sim w.words Quat.translate β w.e.correction v ∧ r.Ready M

end OAI.NumberTheory.BSD.RADCOM.Diag.Rig
