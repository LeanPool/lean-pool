/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32DenseInitialCore
public import LeanPool.Freely290.Candidate32FullInterval353
public import LeanPool.Freely290.Candidate32ThreeShiftOrbit353Tail

/-! # Candidate 32 dense 353

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

theorem candidate32Dense353Bound : ∀ r, candidate32ThreeShiftOrbit353Tail.cost r ≤ 38 :=
  by decide +kernel

theorem candidate32Dense353Universal :
    Universal candidate32ThreeShiftOrbit353Matrix.toQuadraticForm' :=
  candidate32DenseUniversal candidate32ThreeShiftOrbit353Tail 38 candidate32Dense353Bound
    (fun _ hn ↦ candidate32FullInterval353Initial hn)

variable {M : Type*} [AddCommGroup M]

theorem candidate32Dense353_universal_of_comp {Q : QuadraticForm ℤ M} (_hchecks : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate32ThreeShiftOrbit353Matrix.toQuadraticForm') : Universal Q := by
  apply universal_of_comp f; rw [hf]; exact candidate32Dense353Universal

end Freely290
