/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12UpgradeTargets
public import LeanPool.Freely290.Candidate12RegularRationalExample01SubformCover

/-! # Candidate 12 upgrade old family 06

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 upgrade old family 06 index data used in the quadratic-form certificates. -/
def candidate12UpgradeOldFamily06Index (j : Fin 4) : Fin 751 :=
  ⟨438 + j.val, by omega⟩

theorem candidate12UpgradeOldFamily06Cross_checked :
    ∀ j : Fin 4,
      ∀ i : Fin 3,
        candidate12UpgradeOldCross (candidate12UpgradeOldFamily06Index j) i =
          candidate12RegularRationalExample01CoveredCross j i :=
  by decide +kernel

theorem candidate12UpgradeOldFamily06Matrix_eq (j : Fin 4) :
    candidate12UpgradeOldTarget (candidate12UpgradeOldFamily06Index j) =
      candidate12RegularRationalExample01CoveredMatrix j :=
  by
  change
    candidate12KnownRegularMatrix
        (candidate12UpgradeOldCross (candidate12UpgradeOldFamily06Index j)) =
      candidate12KnownRegularMatrix (candidate12RegularRationalExample01CoveredCross j)
  congr 1
  funext i
  exact candidate12UpgradeOldFamily06Cross_checked j i

variable {M : Type*} [AddCommGroup M]

theorem candidate12UpgradeOldFamily06_universal_of_comp (j : Fin 4)
    {Q : QuadraticForm ℤ M} (_ : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate12UpgradeOldTarget
            (candidate12UpgradeOldFamily06Index j)).toQuadraticForm') :
    Universal Q :=
  by
  have hform :=
    congrArg (fun A : Matrix (Fin 4) (Fin 4) ℤ ↦ A.toQuadraticForm')
      (candidate12UpgradeOldFamily06Matrix_eq j)
  apply universal_of_comp f
  rw [hf, hform]
  exact candidate12RegularRationalExample01Covered_universal j

end Freely290
