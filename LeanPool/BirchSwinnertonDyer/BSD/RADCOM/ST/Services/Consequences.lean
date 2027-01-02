/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Services
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Upgrade
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.SepTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.ExcessDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Trace
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.ActionDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Chain
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-! # Consequences of `Services` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.ST
open Filter OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Quaternion

theorem _root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.Prefull.st
    {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Prefull R) : Law F :=
  UpgradeService.law h

end OAI.NumberTheory.BSD.RADCOM.ST
