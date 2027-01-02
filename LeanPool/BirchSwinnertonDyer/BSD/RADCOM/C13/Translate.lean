/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Setup
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Primed
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Translation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Reference
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.TransferAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Translation service
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13

/-- Proposition class asserting the translation property for mixed systems with core, energy and
transfer data. -/
class Translate : Prop where
  translates
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Coords] [D.Coords]
    [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [W.RRegular Ps] [D.RRegular Ps]
{G : QGroup}
    (i : W.Strong D) [i.Coords] (Q : Tests T W.N)
    (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (M : Mix T D n) [M.Core] [M.Energy] [M.Transfer] :
    Setup T D R →
    PhaseV.PrimedAll Q K R →
    M.Calibrated (Q.c.push i.c) →
    M.Aligned i.toMap (·.Ready R) (·.Ready (R.push i)) →
    M.Translates Ps

end OAI.NumberTheory.BSD.RADCOM.C13
