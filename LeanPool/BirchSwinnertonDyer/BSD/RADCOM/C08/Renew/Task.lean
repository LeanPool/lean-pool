/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Renew.Ability
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Rotor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Rotation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.LimitHere
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Single-line renewal theorem (statement)

See `OAI.NumberTheory.BSD.RADCOM.C08.Renew.Ability`. In a here-compatible constant strong
extension to an unrestricted ultralimit we have simultaneous ability
to renew all ready phase RFs according to bare vertical data. No
assumptions of existence of ready phase RFs.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh
universe u

/-- Theorem interface: along a constant extension to an ultralimit, all ready phase families are
simultaneously renewable. -/
class AbilityTheory : Prop where
  ability {ι : Type u} [Small.{1} ι]
    {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [W.Scaled] [D.Scaled] [W.TorComplete] [D.TorComplete]
    (L : Limit U (fun _ => W) D) [L.Here] (i : L.Const) [i.Here]
    {S : GoodSet} {G : QGroup} (R : Rotation (W.evalBase S) G) :
    Ability L.toUltra i.toMap R.rotor.action (·.Ready R) (·.Ready (R.push i.toStrong))

end OAI.NumberTheory.BSD.RADCOM.Renew
