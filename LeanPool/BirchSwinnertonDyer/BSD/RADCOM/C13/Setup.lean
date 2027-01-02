/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Rotation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Full
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.IsoSat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-! # Setup for the translation argument -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13

variable {W : Coh} [W.Here] {Ps : GoodSet} {G : QGroup}

/-- Standing assumptions beyond the usual instances. -/
structure Setup (T : Tower) (D : Coh) [D.Here] (R : Rotation (W.evalBase Ps) G) : Prop where
  good {p} : p ∈ Ps → T.E.Good p
  aux {p} : p ∈ Ps → Curve.aux.Good p
  full : G.Full
  haar : R.Haar
  trace : R.Trace T.E.tr
  sat : D.IsoSat D.place

end OAI.NumberTheory.BSD.RADCOM.C13
