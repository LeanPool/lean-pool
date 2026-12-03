/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25PrimeRational281Core

/-! # Candidate 25 prime rational 281 indexed window

Finite checks and representation data for escalation candidate 25.
-/

@[expose] public section
namespace Freely290

theorem candidate25PrimeRational281IndexedWindow_universal_of_comp
    {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate25PrimeRational281Matrix.toQuadraticForm') : Universal Q := by
  apply candidate25CyclicGrouped170Small_universal_of_comp 16 hc f
  change Q.comp f = (candidate25FullUpgradeQuadTarget 281).toQuadraticForm'
  exact hf.trans (matrixQuadraticEqCheck_sound (A := candidate25PrimeRational281Matrix)
    (B := candidate25FullUpgradeQuadTarget 281) (by decide +kernel))

end Freely290
