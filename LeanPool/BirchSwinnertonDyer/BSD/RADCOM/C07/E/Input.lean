/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.InputDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Rotor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Prefull phase RFs give kernel inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)

/-- The kernel datum on a phase RF tape. -/
@[simps] def kernel (w : ℝ) : Kernel W G where
  obj := F.fam.T w
  ker := F.ker w
  width := max w 0
  ρ := F.fam.ρ

/-- Theorem interface: the profile kernel of a prefull phase family is a valid input for its rotor.
-/
class InputThm : Prop where
  input {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
      {R : Rotation (W.evalBase S) G} (h : F.Prefull R) (w : ℝ) : (F.kernel w).Input R.rotor

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
