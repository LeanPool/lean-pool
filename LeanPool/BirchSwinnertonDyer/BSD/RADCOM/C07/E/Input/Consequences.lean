/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.InputProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.InputDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Rotor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-! # Consequences of `Input` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)

lemma Prefull.input [W.Here] [W.TorComplete]
    {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Prefull R) (w : ℝ) : (F.kernel w).Input R.rotor :=
  InputThm.input h w

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
