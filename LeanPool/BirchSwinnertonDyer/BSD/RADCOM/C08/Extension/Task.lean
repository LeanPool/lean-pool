/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.PadSupply
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Rotor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Rotation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.LinearDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.LimitHere
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Extension theorem interface -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag
universe u

/-- Theorem interface for extension: lifting along a joint ultralimit, given an optimal action with
pad supply. -/
class ExtensionTheory : Prop where
  extension {ι : Type u} [Small.{1} ι]
    {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [W.Scaled] [D.Scaled] [W.TorComplete] [D.TorComplete]
    [D.Linear KB] (L : Joint U W D) [L.Here] (i : L.Const) [i.Here]
    {S : GoodSet} {G : QGroup} (R : Rotation (W.evalBase S) G)
    [R.rotor.action.Optimal] (pad : R.rotor.action.PadSupply)
    (T : Tower) [T.Laws] :
    Extension T L i.toMap R.rotor.action (·.Ready R) (·.Ready (R.push i.toStrong))

end OAI.NumberTheory.BSD.RADCOM.Renew
