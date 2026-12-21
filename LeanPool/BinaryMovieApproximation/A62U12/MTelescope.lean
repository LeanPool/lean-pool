/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.FCurrent

/-! Doob affinities telescope over a whole visit, while mass potentials cancel
on the *stationary chain*, not individually on every edge. -/

@[expose] public section
noncomputable section
namespace A62U12
variable {X : Type*}
/-- A nonempty path is given by its first vertex and the list of later vertices. -/
def pathReward (g : X → X → ℝ) (x : X) : List X → ℝ
  | [] => 0
  | y::ys => g x y + pathReward g y ys
/-- Last state in the list of successors, or the initial state if the list is empty. -/
def endState (x : X) : List X → X
  | [] => x
  | y::ys => endState y ys

theorem path_gradient (g : X → X → ℝ) (v : X → ℝ) (x : X) (xs : List X) :
    pathReward (fun i j => g i j+v j-v i) x xs =
      pathReward g x xs + v (endState x xs) - v x := by
  induction xs generalizing x with
  | nil => simp [pathReward,endState]
  | cons y ys ih => simp only [pathReward,endState,ih]; ring

theorem doob_affinity {q r h k : ℝ} (hq : 0 < q) (hr : 0 < r) (hh : 0 < h) (hk : 0 < k) :
    Real.log ((q*k/h)/(r*h/k)) = Real.log (q/r)+2*(Real.log k-Real.log h) := by
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) hh.ne',
    Real.log_div (by positivity) hk.ne', Real.log_mul hq.ne' hk.ne',Real.log_mul hr.ne' hh.ne',
    Real.log_div hq.ne' hr.ne']; ring

theorem stationary_potential_cancels [Fintype X] (F : X → X → ℝ) (v : X → ℝ)
    (hbal : ∀ i, ∑ j, F i j = ∑ j, F j i) :
    ∑ i, ∑ j, F i j * (v j - v i) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hbal]

theorem visited_affinity_budget (g : X → X → ℝ) (v : X → ℝ) (c M : ℝ)
    (hg : ∀ i j, g i j ≤ c) (hv : ∀ i j, v j - v i ≤ M) (x : X) (xs : List X) :
    pathReward (fun i j => g i j+v j-v i) x xs ≤ c*xs.length + M := by
  have h : pathReward g x xs ≤ c*xs.length := by
    induction xs generalizing x with
    | nil => simp [pathReward]
    | cons y ys ih => simp only [pathReward,List.length_cons,Nat.cast_add,Nat.cast_one]
                      linarith [ih y,hg x y]
  rw [path_gradient]; linarith [hv x (endState x xs)]
end A62U12
