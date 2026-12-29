/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.GammaDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Renew.Event
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Renew.InduceDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.CapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Renew.HatTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Hat.Proof

/-! # Consequences of `HatTheory` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Renew

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}

theorem PhaseRF.Ready.hats [W.Scaled] [W.TorComplete]
    {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Ready R) : F.HatLaw R :=
  HatTheory.law h

end OAI.NumberTheory.BSD.RADCOM
