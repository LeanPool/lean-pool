/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Generic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Diagram.RackMap

/-!
# Transport of restrictions along strong extensions

The functor on R is strict (additive, and preserves distinguished
subobjects and quotients), exact and length-preserving, literally
commuting with vertex evaluations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

/-- Transport of restriction laws. -/
class RFTransport : Prop where
  map {W V : Coh} [W.Here] [V.Here] (F : W.Strong V) [F.Here] {X : W.C.RF} {P : GoodSet} :
    X.IsRF P → (F.c.table X).IsRF P
  reflect {W V : Coh} [W.Here] [V.Here] (F : W.Strong V) [F.Here] {X : W.C.RF} {P : GoodSet} :
    X.Valid → (F.c.table X).IsRF P → X.IsRF P

end OAI.NumberTheory.BSD.RADCOM
