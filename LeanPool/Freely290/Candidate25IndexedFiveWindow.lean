/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25CosetTail
public import LeanPool.Freely290.Candidate25FullUpgradeTargets
public import LeanPool.Freely290.SharedBinaryIndexedWindow

/-! # Candidate 25 indexed five window

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The data and indices for candidate 25 five window entry. -/
structure Candidate25FiveWindowEntry where
  /-- The target of the certified substitution or lookup. -/
  target : Fin 848
  /-- The finite code specifying the form and its check ranges. -/
  code : Candidate25FullUpgradeCode
  /-- The discr used in this certificate. -/
  discr : ℕ
  /-- The alternate used in this certificate. -/
  alternate : Bool
  /-- The shape used in this certificate. -/
  shape : SplitBinaryQuartic
  /-- The basis index used in this certificate. -/
  basisIndex : Fin 4
  /-- The bound used to delimit the finite search. -/
  bound : ℕ
  /-- The four used in this certificate. -/
  four : ℕ
  /-- The pairs used in this certificate. -/
  pairs : List (ℤ × ℤ)
  /-- The excluded used in this certificate. -/
  excluded : List ℕ

/-- The shift data used in the quadratic-form certificates. -/
def Candidate25FiveWindowEntry.shift (v : Candidate25FiveWindowEntry) (r : Fin 5) : ℕ :=
  if v.alternate then ![1, 5, 1, 2, 5] r else ![1, 5, 2, 1, 5] r

/-- The condition checked during replay of the valid certificate. -/
def Candidate25FiveWindowEntry.Valid (v : Candidate25FiveWindowEntry)
    (B : Fin 4 → BinaryWindowBasis) : Prop :=
  candidate25FullUpgradeDelta v.code = (v.discr : ℤ) ∧
    candidate25FullUpgradeMatrix v.code = v.shape.matrix ∧
      matrixQuadraticEqCheck (candidate25FullUpgradeQuadTarget v.target) v.shape.matrix =
          true ∧
        (∀ r : Fin 5, Candidate25CosetGood r.val (v.discr * (v.shift r) ^ 2)) ∧
          (∀ r : Fin 5, (v.discr * (v.shift r) ^ 2 + 28) / 29 ≤ v.bound) ∧
            v.excluded.all (fun e ↦ decide (e ∈ critical)) = true ∧
              (v.shape.sharedWindow (B v.basisIndex) v.pairs |||
                    (fourMultipleMask v.four ||| smallExceptionMask v.excluded)) &&&
                  (2 ^ v.bound - 1) =
                2 ^ v.bound - 1

instance (v : Candidate25FiveWindowEntry) (B : Fin 4 → BinaryWindowBasis) :
    Decidable (v.Valid B) :=
  by
  unfold Candidate25FiveWindowEntry.Valid
  infer_instance

theorem Candidate25FiveWindowEntry.universal (v : Candidate25FiveWindowEntry)
    (B : Fin 4 → BinaryWindowBasis) (h : v.Valid B) {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate25FullUpgradeQuadTarget v.target).toQuadraticForm') :
    Universal Q :=
  by
  obtain ⟨hd, hm, ht, hrow, hcost, hsmall, hwindow⟩ := h
  let T := candidate25CosetTail v.code v.discr hd v.shift hrow
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_matrix_eq v.shape T hm
      (B v.basisIndex) v.bound v.four v.pairs v.excluded hcost _ hwindow hc f
      (hf.trans (matrixQuadraticEqCheck_sound ht))
  intro e he _
  exact of_decide_eq_true (List.all_eq_true.mp hsmall e he)

end Freely290
