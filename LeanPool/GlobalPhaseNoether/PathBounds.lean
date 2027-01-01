/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.Variational

/-! Finite path aggregation bounds. -/

@[expose] public section

namespace LeanNoether

open BigOperators

variable {I : Type}
noncomputable section

/-! Finite path aggregation.  These bounds are bookkeeping tools for a later
finite-support conservation proof; they do not replace that proof. -/

/-- The centered defect between consecutive states of a path when the acceleration is zero. -/
def pathStepResidual [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (n : ℕ) : ℝ :=
  centeredDefect U h (states n) (states (n + 1)) (fun _ => 0)

/-- Sum the zero-acceleration step residuals over the first `N` steps of the path. -/
def pathResidualTotal [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (N : ℕ) : ℝ :=
  Finset.sum (Finset.range N) (pathStepResidual U h states)

theorem pathResidualTotal_zero [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) : pathResidualTotal U h states 0 = 0 := by
  simp [pathResidualTotal]

theorem pathResidualTotal_succ [Fintype I] (U : Coordinate I → ℝ) (h : ℝ)
    (states : ℕ → Coordinate I) (N : ℕ) :
    pathResidualTotal U h states (N + 1) =
      pathResidualTotal U h states N + pathStepResidual U h states N := by
  simp [pathResidualTotal, Finset.sum_range_succ]

theorem pathResidualTotal_abs_le [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (states : ℕ → Coordinate I) (N : ℕ) :
    |pathResidualTotal U h states N| ≤
      Finset.sum (Finset.range N) (fun n => |pathStepResidual U h states n|) := by
  unfold pathResidualTotal
  exact Finset.abs_sum_le_sum_abs (pathStepResidual U h states) (Finset.range N)

theorem pathResidualTotal_bound [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (states : ℕ → Coordinate I)
    (N : ℕ) (r : ℝ)
    (hr : ∀ n < N, |pathStepResidual U h states n| ≤ r) :
    |pathResidualTotal U h states N| ≤ N * r := by
  calc
    |pathResidualTotal U h states N| ≤
        Finset.sum (Finset.range N) (fun n => |pathStepResidual U h states n|) :=
      pathResidualTotal_abs_le U h states N
    _ ≤ Finset.sum (Finset.range N) (fun _n => r) :=
      Finset.sum_le_sum (fun n hn => hr n (Finset.mem_range.mp hn))
    _ = N * r := by simp

theorem pathStepResidual_zero_of_exact_work [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (states : ℕ → Coordinate I)
    (n : ℕ)
    (hwork : oneStepPotentialWork U h (states n) (states (n + 1))
      (fun _ : I => 0) = h ^ 2 * normSq (fun _ : I => 0) / 2) :
    pathStepResidual U h states n = 0 := by
  exact (centeredDefect_zero_iff U h (states n) (states (n + 1)) (fun _ => 0)).2 hwork

theorem pathResidualTotal_zero_of_exact_work [Fintype I]
    (U : Coordinate I → ℝ) (h : ℝ) (states : ℕ → Coordinate I)
    (N : ℕ)
    (hwork : ∀ n < N,
      oneStepPotentialWork U h (states n) (states (n + 1))
        (fun _ : I => 0) = h ^ 2 * normSq (fun _ : I => 0) / 2) :
    pathResidualTotal U h states N = 0 := by
  unfold pathResidualTotal
  apply Finset.sum_eq_zero
  intro n hn
  exact pathStepResidual_zero_of_exact_work U h states n
    (hwork n (Finset.mem_range.mp hn))

/-- The contribution to the total residual from the `M` steps starting at index `N`. -/
def pathResidualDifference [Fintype I] (U : Coordinate I → ℝ)
    (h : ℝ) (states : ℕ → Coordinate I) (N M : ℕ) : ℝ :=
  pathResidualTotal U h states (N + M) - pathResidualTotal U h states N

theorem pathResidualDifference_zero [Fintype I] (U : Coordinate I → ℝ)
    (h : ℝ) (states : ℕ → Coordinate I) (N : ℕ) :
    pathResidualDifference U h states N 0 = 0 := by
  unfold pathResidualDifference
  simp

theorem pathResidualDifference_expanded [Fintype I] (U : Coordinate I → ℝ)
    (h : ℝ) (states : ℕ → Coordinate I) (N M : ℕ) :
    pathResidualDifference U h states N M =
      Finset.sum (Finset.range (N + M)) (pathStepResidual U h states) -
        Finset.sum (Finset.range N) (pathStepResidual U h states) := by
  rfl

end
end LeanNoether
