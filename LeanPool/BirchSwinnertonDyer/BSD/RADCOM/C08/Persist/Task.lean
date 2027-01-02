/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Persist.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Rotor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-! # Persistence theorem interface -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C08

/-- Theorem interface: compatible Haar rotations give preservation of core families along a strong
map. -/
class Persistence : Prop where
  preserve
{W V : Coh} [W.Here] [V.Here]
    (F : W.Strong V) [F.toMap.Here]
    {P : GoodSet} {G : QGroup}
    (R : Rotation (W.evalBase P) G) (S : Rotation (V.evalBase P) G)
    (hr : R.Haar) (hs : S.Haar)
    (compat : ∀ p ω, S.h p ω = R.h p (F.toMap.eval (some p.val) ω)) :
    F.PreserveCore R.rotor.action S.rotor.action

end OAI.NumberTheory.BSD.RADCOM.C08
