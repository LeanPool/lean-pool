/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.DegDefs

/-!
# Generic strikes and preservation of interval calls
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR Set

variable {L : Type*} [Len L]

/-- Calls with an added indicator charge admit optimizers at generic strikes. -/
def Strike [SemilatticeInf L] (d : Deg L ℝ) : Prop :=
  ∀ x, d.Reg x → ∀ c : ℝ, 0 ≤ c → ∀ᵐ t, ∃ y,
    (d.plus (fun z => c * len (z ⊓ x))).Opt t y

/-- Extension with preservation of interval calls (even though the regular
set may grow). -/
structure Echo [Preorder L] (d d' : Deg L ℝ) : Prop where
  reg {x} : d.Reg x → d'.Reg x
  eq {x} : d.Reg x → d'.deg x = d.deg x
  bound {x y t b} (hx : d.Reg x) (hy : d.Reg y)
    (h : ∀ z ∈ Icc x y, d.Reg z → d.score t z ≤ b) :
    ∀ z ∈ Icc x y, d'.Reg z → d'.score t z ≤ b

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
