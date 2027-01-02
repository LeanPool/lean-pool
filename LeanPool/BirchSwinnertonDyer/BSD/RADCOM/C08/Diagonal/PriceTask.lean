/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PriceDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.CapDefs

/-! # Price theorem interface -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

namespace Rotor

variable {W : Coh} {G : QGroup}

/-- Properties of the universal price, and symmetry behind them. -/
structure PriceSpec (R : Rotor W G) : Prop where
  /-- Two-tape symmetry: normalized length is symmetric by reversing.
  Written here without denominators. -/
  len_diag {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
      {P : Profile G} (hP : P.Lsc) :
    len (T.diag S P) = T.ρ * W.cap S.obj (S.ker P) T.width
  /-- Universality. -/
  cost {T : Kernel W G} (hT : T.Input R) {P : Profile G} (hP : P.Lsc)
      {w : ℝ} (hw : T.width = max w 0) :
    T.cost P = R.price.cost w P
  basic : R.price.Basic
  lsc (w : ℝ) : LowerSemicontinuous (R.price.cost w)

end Rotor

namespace C08

/-- Theorem interface: every lawful rotor with tapes satisfies the price specification. -/
class PriceTheory : Prop where
  spec {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.PriceSpec

end C08

end OAI.NumberTheory.BSD.RADCOM
