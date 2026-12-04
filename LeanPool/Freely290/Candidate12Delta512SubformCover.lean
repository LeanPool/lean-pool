/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12Delta512Certificate
public import LeanPool.Freely290.OneTwoThreeCrossNineteenCandidate
public import LeanPool.Freely290.QuaternaryEscalation

/-! # Candidate 12 delta 512 subform cover

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 delta 512 covered cross data used in the quadratic-form certificates. -/
def candidate12Delta512CoveredCross (i : Fin 12) : Fin 3 → ℤ :=
  (#[![-3, -4, 3], ![-3, 1, 0], ![3, -1, 0], ![3, 4, -3], ![-2, -3, -3], ![-2, 1, 5],
          ![2, -1, -5], ![2, 3, 3], ![-1, -5, 0], ![-1, 4, 1], ![1, -4, -1], ![1, 5, 0]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The integral matrix for the candidate 12 delta 512 covered change computation. -/
def candidate12Delta512CoveredChange (i : Fin 12) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]],
          ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
          ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
          ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, 1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

/-- The integral matrix for the candidate 12 delta 512 covered computation. -/
def candidate12Delta512CoveredMatrix (i : Fin 12) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, candidate12Delta512CoveredCross i 0],
    ![0, 2, -1, candidate12Delta512CoveredCross i 1],
    ![0, 0, 3, candidate12Delta512CoveredCross i 2], ![0, 0, 0, 10]]

theorem candidate12Delta512Covered_checked :
    ∀ i : Fin 12,
      matrixSubformCheck (candidate12Delta512CoveredMatrix i) candidate12Delta512Matrix
          (candidate12Delta512CoveredChange i) =
        true :=
  by decide +kernel

theorem candidate12Delta512Covered_universal (i : Fin 12) :
    Universal (candidate12Delta512CoveredMatrix i).toQuadraticForm' :=
  matrixSubformCheck_universal (candidate12Delta512Covered_checked i)
    candidate12Delta512_universal

theorem candidate12Delta512CoveredMatrix_apply (i : Fin 12) (x : Fin 4 → ℤ) :
    (candidate12Delta512CoveredMatrix i).toQuadraticForm' x =
      x 0 ^ 2 + x 0 * x 1 - x 0 * x 2 + 2 * x 1 ^ 2 - x 1 * x 2 + 3 * x 2 ^ 2 +
              10 * x 3 ^ 2 +
            candidate12Delta512CoveredCross i 0 * x 0 * x 3 +
          candidate12Delta512CoveredCross i 1 * x 1 * x 3 +
        candidate12Delta512CoveredCross i 2 * x 2 * x 3 :=
  by
  rw [← matrixValue_eq_form]
  simp [matrixValue, candidate12Delta512CoveredMatrix, Fin.sum_univ_succ]
  ring

/-- The condition checked during replay of the candidate 12 delta 512 subform code certificate. -/
def candidate12Delta512SubformCodeCheck (c : Fin 3 → ℤ) : Bool :=
  decide (∃ i : Fin 12, c = candidate12Delta512CoveredCross i)

theorem candidate12Delta512SubformCodeCheck_universal
    {c : QuaternaryCode oneTwoThreeCrossNineteen 10}
    (h : candidate12Delta512SubformCodeCheck (fun j ↦ (c j).val) = true) :
    Universal (quaternaryForm oneTwoThreeCrossNineteen 10 c) :=
  by
  unfold candidate12Delta512SubformCodeCheck at h
  obtain ⟨i, hi⟩ := of_decide_eq_true h
  have hc (j : Fin 3) : (c j).val = candidate12Delta512CoveredCross i j := congrFun hi j
  have hform :
    quaternaryForm oneTwoThreeCrossNineteen 10 c =
      (candidate12Delta512CoveredMatrix i).toQuadraticForm' :=
    by
    apply QuadraticMap.ext
    intro x
    rw [quaternaryForm_apply, oneTwoThreeCrossNineteen_apply,
      candidate12Delta512CoveredMatrix_apply]
    change
      x 0 ^ 2 + x 0 * x 1 - x 0 * x 2 + 2 * x 1 ^ 2 - x 1 * x 2 + 3 * x 2 ^ 2 +
                10 * x 3 ^ 2 +
              (c 0).val * x 0 * x 3 +
            (c 1).val * x 1 * x 3 +
          (c 2).val * x 2 * x 3 =
        _
    rw [hc 0, hc 1, hc 2]
  rw [hform]
  exact candidate12Delta512Covered_universal i

end Freely290
