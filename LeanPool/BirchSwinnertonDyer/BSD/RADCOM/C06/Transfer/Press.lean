/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Supply
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.GridProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Realize

/-!
# Using a strict PP synthetic category
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

/-- The package available once we have both a studio
and a strict tensor model. -/
structure Press {C : Sheet} [C.Length] [C.Tensor] (b : Blocks)
    {M : Meter W} [Monoid M.S.Lane]
    (d : State W P E) (q : Braid M.S) (r : Rep M.Q C) (F : C.Map (W.R P)) : Prop where
  base : b.pool ⊆ M.g.base
  coeff : q.Strict M.coeff
  ids : IdEdges M.coeff
  valid : d.Valid 1
  free : Free (d.play M) r
  strict : (M.braid q).Strict r
  studio : HasStudio d r
  eval : Realizes F r (d.play M)

/-- The property that a press on a strict synthetic category yields a supply of tensor walls. -/
class UsePress : Prop where
  use
    {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {C : Sheet} [C.Ab] [C.Length] [C.Ranked]
    [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength]
    {b : Blocks} {M : Meter W} [Monoid M.S.Lane]
    {d : State W P E} {q : Braid M.S} {r : Rep M.Q C}
    {F : C.Map (W.R P)} [F.Total] [F.PP] [F.LengthPreserving] :
    Press b d q r F →
    ∃ Y z, Supplied b (d.window b.s) Y F z

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
