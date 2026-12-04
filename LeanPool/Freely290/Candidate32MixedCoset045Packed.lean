/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32MixedCoset045BinaryWindow

/-! # Candidate 32 mixed coset 045 packed

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

theorem candidate32MixedCoset045Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate32MixedCoset045Matrix.toQuadraticForm') : Universal Q :=
  candidate32MixedCoset045BinaryWindow_universal_of_comp hc f hf

end Freely290
