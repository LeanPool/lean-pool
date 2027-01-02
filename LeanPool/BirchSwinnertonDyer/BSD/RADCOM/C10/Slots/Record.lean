/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Portfolio
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.ProgEval
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Slots
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Rec.Law

/-! Recording compatible evaluations along a portfolio. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Portfolio

variable {s : Kit} {Ω : Samples} {I : Type 1} [LE I] {G : Sheet}

/-- A choice of evaluation for every program of the portfolio. -/
structure Record (p : Portfolio s Ω I) (Φ : s.N.Map G) where
  /-- The evaluation chosen for each program of the portfolio. -/
  eval (i : I) : (p.prog i).Eval Φ

namespace Record
variable {p : Portfolio s Ω I} {Φ : s.N.Map G}
variable (r : p.Record Φ)

/-- The run over the portfolio indices given by the stages and recorded evaluations. -/
abbrev run {C D : Type} [Fintype C] [Fintype D] (a : D ↪ C)
    (y : Φ.Link) : Run s (Ω.power C) (a : D → C) G.Cut where
  Idx := I
  stage i := (p.prog i).stage a y.src
  eval i := (r.eval i).atWord C y

variable [G.Tensor] [G.Rectangle] [Φ.Sym] [Φ.PP]

/-- The property that the recorded evaluations are natural and compatible with lifting along steps.
-/
structure Coherent (M : G.Ob) : Prop where
  natural (i) : (r.eval i).Natural M
  lift {i j : I} (h : i ≤ j) {C : Type} [Fintype C] [Nonempty C]
      (y : Φ.Link) (T : (p.prog i).Tpl C y.src) :
    (r.eval j).atWord C y ((p.step h).lift T) = (r.eval i).atWord C y T

variable [G.Length]

/-- Portfolio realizes all words and choices of active slots. -/
structure StageLaw (S : Slots Φ) : Prop extends r.Coherent S.M where
  law {C D : Type} [Fintype C] [Fintype D] [Nonempty C] [Nonempty D]
      (a : D ↪ C) (y : Φ.Link) :
    (r.run a y).Law (S.read a y) (S.host C y).full

end Record
end OAI.NumberTheory.BSD.RADCOM.C10.Portfolio
