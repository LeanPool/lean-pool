/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Internal returns — signatures

`ReturnTheory.{u}` where u is the universe of your (small) index type.
Any unrestricted limit V of powers of a monster W admits returns
for constant maps. See `Sat.Defs` for the return API.

`ReturnTheory.{0}` also supplies completeness on the monster itself.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
universe u

/-- Return from unrestricted ultralimits (see `Returns`). -/
class ReturnTheory : Prop where
  returns {ι : Type u} [Small.{0} ι] [Small.{1} ι]
    {U : Ultrafilter ι} [FreeUl U]
    {W V : Coh} [W.Core] [W.Monster] [V.Core]
    (L : Limit U (fun _ => W) V) (D : L.Const) :
    Returns D.toStrong
  complete (W : Coh) [W.Core] [W.Monster] : W.FormComplete ∧ W.TorComplete

end OAI.NumberTheory.BSD.RADCOM.Coh
