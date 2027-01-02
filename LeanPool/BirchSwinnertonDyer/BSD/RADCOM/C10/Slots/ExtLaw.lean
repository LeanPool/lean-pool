/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Pack
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Tensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Packs on external coefficients. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
    {W V D : Coh} [W.Strict] [V.Strict] {F : W.Strong V} {L : Joint U V D}
    {N : Sheet} [N.Tensor] {Φ : N.Map D.G} [Φ.PP] [Φ.Sym]

/-- The laws of an external pack assignment: compatibility with links, zero, one, sums and products.
-/
structure ExtLaw (ext : Φ.Link → Pack F L) : Prop where
  nl (y) : (ext y).NL
  base (y) : (ext y).base = y.tgt
  graph (y z : Φ.Link) {f : N.Arr} :
    (f :ₒ y.src ⟶ z.src) → (ext y).Graph (ext z) (y.arr z f)
  zero : (ext 0).Same 0
  one : (ext 1).Same 1
  plus (y z) : (ext (y ⊞ z)).Same (ext y + ext z)
  mul (y z) : (ext (y * z)).Same (ext y * ext z)

end OAI.NumberTheory.BSD.RADCOM.C10
