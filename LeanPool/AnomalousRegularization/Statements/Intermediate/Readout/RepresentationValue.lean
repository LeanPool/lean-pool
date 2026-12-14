/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.Readout.Representation

/-! The field `U = F + ∑_l G_l` that a representation represents.
-/

@[expose] public section

open Homogenization

namespace AVRegularity

/-- `U x = F x + ∑_l G_l x`, the exact finite sum. -/
def Representation.value {H : Type*} [AddCommGroup H] (r : Representation H) : Vec 2 → H :=
  fun x => r.base x + (r.profiles.map fun p => p.1 x).sum

end AVRegularity
