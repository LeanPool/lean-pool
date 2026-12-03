/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.BitPlaneSquarefreeRows

/-! # Bit plane admissible exceptions -/


@[expose] public section
namespace Freely290.BitPlane

/-- The admissible exceptions data used in the quadratic-form certificates. -/
def InitialBatch.admissibleExceptions (B : InitialBatch) : Bool :=
  B.exceptions.all fun e ↦
    decide (Squarefree (boolValue e.bits) → boolValue e.bits ∈ critical)

theorem InitialBatch.admissibleExceptions_sound {B : InitialBatch}
    (h : B.admissibleExceptions = true) {e : InitialException} (he : e ∈ B.exceptions) :
    Squarefree (boolValue e.bits) → boolValue e.bits ∈ critical :=
  of_decide_eq_true (List.all_eq_true.mp h e he)

end Freely290.BitPlane
