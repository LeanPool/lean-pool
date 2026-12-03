/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryIndexedWindow

/-! # Indexed periodic coset window -/


@[expose] public section
namespace Freely290

/-- One concrete code, one row-pattern index, and the bounded binary certificate. -/
structure IndexedPeriodicCosetWindow (Code : Type*) (total : ℕ) where
  /-- The target of the certified substitution or lookup. -/
  target : Fin total
  /-- The finite code specifying the form and its check ranges. -/
  code : Code
  /-- The discr used in this certificate. -/
  discr : ℕ
  /-- The pattern used in this certificate. -/
  pattern : ℕ
  /-- The shape used in this certificate. -/
  shape : SplitBinaryQuartic
  /-- The basis index used in this certificate. -/
  basisIndex : Fin 8
  /-- The bound used to delimit the finite search. -/
  bound : ℕ
  /-- The four used in this certificate. -/
  four : ℕ
  /-- The pairs used in this certificate. -/
  pairs : List (ℤ × ℤ)
  /-- The excluded used in this certificate. -/
  excluded : List ℕ

namespace IndexedPeriodicCosetWindow

variable {Code : Type*} {total : ℕ}

/-- The geometry data used in the quadratic-form certificates. -/
def Geometry (v : IndexedPeriodicCosetWindow Code total)
    (raw : Code → Matrix (Fin 4) (Fin 4) ℤ)
    (targets : Fin total → Matrix (Fin 4) (Fin 4) ℤ) (B : Fin 8 → BinaryWindowBasis) :
    Prop :=
  raw v.code = v.shape.matrix ∧
    matrixQuadraticEqCheck (targets v.target) v.shape.matrix = true ∧
      v.excluded.all (fun e ↦ decide (e ∈ critical)) = true ∧
        (v.shape.sharedWindow (B v.basisIndex) v.pairs |||
              (fourMultipleMask v.four ||| smallExceptionMask v.excluded)) &&&
            (2 ^ v.bound - 1) =
          2 ^ v.bound - 1

instance (v : IndexedPeriodicCosetWindow Code total)
    (raw : Code → Matrix (Fin 4) (Fin 4) ℤ)
    (targets : Fin total → Matrix (Fin 4) (Fin 4) ℤ) (B : Fin 8 → BinaryWindowBasis) :
    Decidable (v.Geometry raw targets B) :=
  by
  unfold Geometry
  infer_instance

theorem universal (v : IndexedPeriodicCosetWindow Code total)
    (raw : Code → Matrix (Fin 4) (Fin 4) ℤ)
    (targets : Fin total → Matrix (Fin 4) (Fin 4) ℤ) (B : Fin 8 → BinaryWindowBasis)
    (hg : v.Geometry raw targets B) (T : PeriodicShiftTailRepresentation (raw v.code))
    (hcost : ∀ r, T.cost r ≤ v.bound) {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (targets v.target).toQuadraticForm') : Universal Q :=
  by
  obtain ⟨hm, ht, hsmall, hwindow⟩ := hg
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_matrix_eq v.shape T hm
      (B v.basisIndex) v.bound v.four v.pairs v.excluded hcost _ hwindow hc f
      (hf.trans (matrixQuadraticEqCheck_sound ht))
  intro e he _
  exact of_decide_eq_true (List.all_eq_true.mp hsmall e he)

end IndexedPeriodicCosetWindow
end Freely290
