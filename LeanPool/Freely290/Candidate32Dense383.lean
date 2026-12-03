/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32DenseInitialCore
public import LeanPool.Freely290.Candidate32FullInterval383
public import LeanPool.Freely290.Candidate32SevenOrbit383Tail

/-! # Candidate 32 dense 383

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

theorem candidate32Dense383Bound : ∀ r, candidate32SevenOrbit383Tail.cost r ≤ 92 := by
  decide +kernel

theorem candidate32Dense383Universal :
    Universal candidate32SevenOrbit383Matrix.toQuadraticForm' :=
  candidate32DenseUniversal candidate32SevenOrbit383Tail 92 candidate32Dense383Bound
    (fun _ hn ↦ candidate32FullInterval383Initial hn)

variable {M : Type*} [AddCommGroup M]

theorem candidate32Dense383_universal_of_comp {Q : QuadraticForm ℤ M}
    (_hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate32SevenOrbit383Matrix.toQuadraticForm') : Universal Q := by
  apply universal_of_comp f; rw [hf]; exact candidate32Dense383Universal

end Freely290
