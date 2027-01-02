/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Here
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Rotation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.GoodSet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Evaluations for rotation systems

Uses an abbreviation so `(W.evalBase P).Ω p` reduces to
`(W.place (some p.val)).Ev` and `p : (W.evalBase P).good` is
interchangeable with `p : P`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- The evaluation base over primes in `P`, with the evaluation space and law of each corresponding
place. -/
abbrev evalBase (W : Coh) [W.Here] (P : GoodSet) : EvalBase where
  good := P
  cofinite := P.cofinite
  Ω p := (W.place (some p.val)).Ev
  μ p := (W.place (some p.val)).law
  prob _ := inferInstance

end OAI.NumberTheory.BSD.RADCOM.Coh
