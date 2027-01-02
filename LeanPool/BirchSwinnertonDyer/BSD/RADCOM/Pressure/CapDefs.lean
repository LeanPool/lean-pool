/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.CohDefs

/-! Capacity notation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

/-- Capacity: unpenalized pressure with an upper constraint, in width notation. -/
def Deg.cap {L : Type*} [LE L] [Len L] (D : Deg L ℝ) (x : L) (t : ℝ) : ℝ :=
  (D.restrict (· ≤ x)).H (-t)

/-- The capacity function of the degree data at the object `A`. -/
abbrev Coh.cap (W : Coh) (A : W.C.Ob) : W.G.Cut → ℝ → ℝ :=
  (W.D A).cap

end OAI.NumberTheory.BSD.RADCOM
