/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Sobolev

/-! The gradient components of a raw order-one jet. -/

@[expose] public noncomputable section

open Homogenization AVRegularity.Sobolev

namespace AVRegularity

/-- The representative of the weak derivative `∂ₖ` of a raw order-one jet `D`. -/
def cellGradComp (D : RawJet2 1 ℂ) (k : Fin 2) : Vec 2 → ℂ :=
  D ⟨⟨1, Nat.one_lt_two⟩, fun _ => k⟩

end AVRegularity
