/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32NaturalMixedCoset106BinaryWindow

/-! # Candidate 32 natural mixed coset 106 packed

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

theorem candidate32NaturalMixedCoset106Packed_universal_of_comp {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate32NaturalMixedCoset106Matrix.toQuadraticForm') :
    Universal Q :=
  candidate32NaturalMixedCoset106BinaryWindow_universal_of_comp hc f hf

end Freely290
