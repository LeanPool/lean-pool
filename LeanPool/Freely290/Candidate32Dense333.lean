/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Dense333Data
public import LeanPool.Freely290.Candidate32Rouse108Orbit333Tail

/-! # Candidate 32 dense 333

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

theorem candidate32Dense333Bound : ∀ r, candidate32Rouse108Orbit333Tail.cost r ≤ 7800 :=
  candidate32Rouse108Orbit333Uniform

theorem candidate32Dense333Universal :
    Universal candidate32Rouse108Orbit333Matrix.toQuadraticForm' :=
  candidate32DenseUniversal candidate32Rouse108Orbit333Tail 7800 candidate32Dense333Bound
    candidate32Dense333Initial

variable {M : Type*} [AddCommGroup M]

theorem candidate32Dense333_universal_of_comp {Q : QuadraticForm ℤ M}
    (_hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate32Rouse108Orbit333Matrix.toQuadraticForm') : Universal Q :=
  by apply universal_of_comp f; rw [hf]; exact candidate32Dense333Universal

end Freely290
