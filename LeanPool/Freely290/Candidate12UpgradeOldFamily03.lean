/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12UpgradeTargets
public import LeanPool.Freely290.Candidate12Delta488SubformCover

/-! # Candidate 12 upgrade old family 03

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 upgrade old family 03 index data used in the quadratic-form certificates. -/
def candidate12UpgradeOldFamily03Index (j : Fin 16) : Fin 751 :=
  ⟨400 + j.val, by omega⟩

theorem candidate12UpgradeOldFamily03Cross_checked :
    ∀ j : Fin 16,
      ∀ i : Fin 3,
        candidate12UpgradeOldCross (candidate12UpgradeOldFamily03Index j) i =
          candidate12Delta488CoveredCross j i :=
  by decide +kernel

theorem candidate12UpgradeOldFamily03Matrix_eq (j : Fin 16) :
    candidate12UpgradeOldTarget (candidate12UpgradeOldFamily03Index j) =
      candidate12Delta488CoveredMatrix j :=
  by
  change
    candidate12KnownRegularMatrix
        (candidate12UpgradeOldCross (candidate12UpgradeOldFamily03Index j)) =
      candidate12KnownRegularMatrix (candidate12Delta488CoveredCross j)
  congr 1
  funext i
  exact candidate12UpgradeOldFamily03Cross_checked j i

variable {M : Type*} [AddCommGroup M]

theorem candidate12UpgradeOldFamily03_universal_of_comp (j : Fin 16)
    {Q : QuadraticForm ℤ M} (_ : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate12UpgradeOldTarget
            (candidate12UpgradeOldFamily03Index j)).toQuadraticForm') :
    Universal Q :=
  by
  have hform :=
    congrArg (fun A : Matrix (Fin 4) (Fin 4) ℤ ↦ A.toQuadraticForm')
      (candidate12UpgradeOldFamily03Matrix_eq j)
  apply universal_of_comp f
  rw [hf, hform]
  exact candidate12Delta488Covered_universal j

end Freely290
