/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Rec.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Eval

/-! Run requirement on root realizations. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.SlotEval

variable {s : Kit} {G : Sheet} [G.Tensor] [G.Length] {r : Root s}
    {Φ : s.N.Map G}

/-- The requirement that every root stage evaluation is contained in a lawful run. -/
def RunOK (E : SlotEval r Φ) (S : Slots Φ) : Prop :=
  ∀ {C D : Type} [Fintype C] [Fintype D] [Nonempty C] [Nonempty D]
      (a : D ↪ C) (y : Φ.Link),
    ∃ run : Run s (r.Ω.power C) (a : D → C) G.Cut,
      run.Law (S.read a y) (S.host C y).full ∧
      run.Contains (r.stage a y.src) (E.eval C y)

end OAI.NumberTheory.BSD.RADCOM.C10.SlotEval
