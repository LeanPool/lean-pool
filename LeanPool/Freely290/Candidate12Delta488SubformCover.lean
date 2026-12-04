/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12Delta488Certificate
public import LeanPool.Freely290.OneTwoThreeCrossNineteenCandidate
public import LeanPool.Freely290.QuaternaryEscalation

/-! # Candidate 12 delta 488 subform cover

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 delta 488 covered cross data used in the quadratic-form certificates. -/
def candidate12Delta488CoveredCross (i : Fin 16) : Fin 3 → ℤ :=
  (#[![-2, -2, -4], ![-2, 0, 6], ![-1, -3, 6], ![-1, -2, -5], ![-1, 1, 6], ![-1, 2, -5],
          ![0, -5, 1], ![0, -2, 6], ![0, 2, -6], ![0, 5, -1], ![1, -2, 5], ![1, -1, -6],
          ![1, 2, 5], ![1, 3, -6], ![2, 0, -6], ![2, 2, 4]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The integral matrix for the candidate 12 delta 488 covered change computation. -/
def candidate12Delta488CoveredChange (i : Fin 16) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -2], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, -2], ![0, 0, 0, 1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, -2], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -2], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, 1]],
          ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -2], ![0, 0, 0, 1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, -2], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, -2], ![0, 0, 0, -1]],
          ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -2], ![0, 0, 0, 1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

/-- The integral matrix for the candidate 12 delta 488 covered computation. -/
def candidate12Delta488CoveredMatrix (i : Fin 16) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, candidate12Delta488CoveredCross i 0],
    ![0, 2, -1, candidate12Delta488CoveredCross i 1],
    ![0, 0, 3, candidate12Delta488CoveredCross i 2], ![0, 0, 0, 10]]

theorem candidate12Delta488Covered_checked :
    ∀ i : Fin 16,
      matrixSubformCheck (candidate12Delta488CoveredMatrix i) candidate12Delta488Matrix
          (candidate12Delta488CoveredChange i) =
        true :=
  by decide +kernel

theorem candidate12Delta488Covered_universal (i : Fin 16) :
    Universal (candidate12Delta488CoveredMatrix i).toQuadraticForm' :=
  matrixSubformCheck_universal (candidate12Delta488Covered_checked i)
    candidate12Delta488_universal

theorem candidate12Delta488CoveredMatrix_apply (i : Fin 16) (x : Fin 4 → ℤ) :
    (candidate12Delta488CoveredMatrix i).toQuadraticForm' x =
      x 0 ^ 2 + x 0 * x 1 - x 0 * x 2 + 2 * x 1 ^ 2 - x 1 * x 2 + 3 * x 2 ^ 2 +
              10 * x 3 ^ 2 +
            candidate12Delta488CoveredCross i 0 * x 0 * x 3 +
          candidate12Delta488CoveredCross i 1 * x 1 * x 3 +
        candidate12Delta488CoveredCross i 2 * x 2 * x 3 :=
  by
  rw [← matrixValue_eq_form]
  simp [matrixValue, candidate12Delta488CoveredMatrix, Fin.sum_univ_succ]
  ring

/-- The condition checked during replay of the candidate 12 delta 488 subform code certificate. -/
def candidate12Delta488SubformCodeCheck (c : Fin 3 → ℤ) : Bool :=
  decide (∃ i : Fin 16, c = candidate12Delta488CoveredCross i)

theorem candidate12Delta488SubformCodeCheck_universal
    {c : QuaternaryCode oneTwoThreeCrossNineteen 10}
    (h : candidate12Delta488SubformCodeCheck (fun j ↦ (c j).val) = true) :
    Universal (quaternaryForm oneTwoThreeCrossNineteen 10 c) :=
  by
  unfold candidate12Delta488SubformCodeCheck at h
  obtain ⟨i, hi⟩ := of_decide_eq_true h
  have hc (j : Fin 3) : (c j).val = candidate12Delta488CoveredCross i j := congrFun hi j
  have hform :
    quaternaryForm oneTwoThreeCrossNineteen 10 c =
      (candidate12Delta488CoveredMatrix i).toQuadraticForm' :=
    by
    apply QuadraticMap.ext
    intro x
    rw [quaternaryForm_apply, oneTwoThreeCrossNineteen_apply,
      candidate12Delta488CoveredMatrix_apply]
    change
      x 0 ^ 2 + x 0 * x 1 - x 0 * x 2 + 2 * x 1 ^ 2 - x 1 * x 2 + 3 * x 2 ^ 2 +
                10 * x 3 ^ 2 +
              (c 0).val * x 0 * x 3 +
            (c 1).val * x 1 * x 3 +
          (c 2).val * x 2 * x 3 =
        _
    rw [hc 0, hc 1, hc 2]
  rw [hform]
  exact candidate12Delta488Covered_universal i

end Freely290
