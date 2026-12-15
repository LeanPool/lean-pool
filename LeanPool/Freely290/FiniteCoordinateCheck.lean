/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

/- Added for the Lean Pool port of Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteCertificate

/-! Coordinatewise checks for replaying finite witness tables. -/

@[expose] public section

namespace Freely290

/-- Check a predicate in coordinate order without constructing a finite set or a proof
for each successful coordinate. -/
def coordinateAllDecision : {count : ℕ} → (Fin count → Bool) → Bool
  | 0, _ => true
  | count + 1, check => check 0 && coordinateAllDecision (fun i : Fin count ↦ check i.succ)

theorem coordinateAllDecision_eq_true {count : ℕ} (check : Fin count → Bool) :
    coordinateAllDecision check = true ↔ ∀ coordinate, check coordinate = true := by
  induction count with
  | zero =>
    simp only [coordinateAllDecision, Fin.forall_fin_zero, iff_self]
  | succ count inductionHypothesis =>
    rw [coordinateAllDecision, Bool.and_eq_true, inductionHypothesis, Fin.forall_fin_succ]

theorem of_coordinateAllDecision_eq_true {count : ℕ} {predicate : Fin count → Prop}
    [∀ i, Decidable (predicate i)]
    (checked : coordinateAllDecision (fun i ↦ decide (predicate i)) = true) :
    ∀ coordinate, predicate coordinate :=
  fun coordinate ↦ of_decide_eq_true ((coordinateAllDecision_eq_true _).mp checked coordinate)

/-- Sum natural numbers in coordinate order for finite counting certificates. -/
def naturalCoordinateSum : {count : ℕ} → (Fin count → ℕ) → ℕ
  | 0, _ => 0
  | count + 1, term => term 0 + naturalCoordinateSum (fun i : Fin count ↦ term i.succ)

theorem naturalCoordinateSum_eq_sum {count : ℕ} (term : Fin count → ℕ) :
    naturalCoordinateSum term = ∑ coordinate, term coordinate := by
  induction count with
  | zero => simp [naturalCoordinateSum]
  | succ count inductionHypothesis =>
    rw [naturalCoordinateSum, Fin.sum_univ_succ, inductionHypothesis]

/-- Encode values in a finite lookup table using an injective natural-number index. -/
def tableMask {Code : Type*} (index : Code → ℕ) : List Code → ℕ
  | [] => 0
  | code :: rest => 2 ^ index code ||| tableMask index rest

theorem tableMask_testBit_eq_true {Code : Type*} {index : Code → ℕ}
    (indexInjective : Function.Injective index) (entries : List Code) (code : Code) :
    (tableMask index entries).testBit (index code) = true ↔ code ∈ entries := by
  induction entries with
  | nil => simp [tableMask]
  | cons head rest inductionHypothesis =>
    simp only [tableMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, inductionHypothesis, List.mem_cons]
    exact or_congr
      ⟨fun equal ↦ (indexInjective equal).symm, fun equal ↦ congrArg index equal.symm⟩ Iff.rfl

end Freely290
