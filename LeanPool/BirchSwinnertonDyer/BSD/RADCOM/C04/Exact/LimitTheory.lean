/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Limit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.UI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Coh
universe u

class RLimitTheory : Prop extends RestrictionTheory, RFUITheory.{u} where
  regular_limit {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
      {W V : Coh} [W.Here] [V.Here] [V.Scaled]
      (L : Limit U (fun _ => W) V)
      (lines : ∀ p : Nat.Primes, L.Lines (fun _ => W.place p) (V.place p))
      (F : W.Strong V) [F.Here]
      (P : GoodSet) [W.RRegular P] [V.RRegular P] :
    L.RFRegular P

end OAI.NumberTheory.BSD.RADCOM
