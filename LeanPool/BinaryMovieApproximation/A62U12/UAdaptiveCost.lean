/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.MTelescope

/-! Allocation by reached prefix versus charging every coordinate on every
trajectory. The square-log boundary loss is additive per visit. -/

@[expose] public section
noncomputable section
namespace A62U12
/-- Survival weight obtained by multiplying the first `n` continuation factors. -/
def survival (c : ℕ → ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, c i
/-- Cumulative work from index zero through index `n`, inclusive. -/
def workPrefix (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), w i

theorem adaptive_prefix_payment (c w : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range J, (survival c j)*(1-c j)*workPrefix w j) +
      (survival c J)*workPrefix w J =
    ∑ i ∈ Finset.range (J+1), (survival c i)*w i := by
  induction J with
  | zero => simp [survival,workPrefix]
  | succ J ih =>
    have hn : survival c (J+1) = survival c J*c J := Finset.prod_range_succ _ _
    have hw : workPrefix w (J+1) = workPrefix w J + w (J+1) := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ,Finset.sum_range_succ (n:=J+1),hn,hw,← ih]
    ring

theorem prefix_stop_partition (c : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range J, survival c j*(1-c j)) + survival c J = 1 := by
  induction J with
  | zero => simp [survival]
  | succ J ih =>
    have hn : survival c (J+1) = survival c J*c J := Finset.prod_range_succ _ _
    rw [Finset.sum_range_succ,hn]; linarith

/-- Reach (past prefix factor) and a fresh coordinate factor separately
conditional on age; conditioning on the stopping level would not factor. -/
theorem reached_new_coordinate {X Y : Type*} [Fintype X] [Fintype Y]
    (α reach : X → ℝ) (β work : Y → ℝ) :
    (∑ x, ∑ y, α x*β y*reach x*work y) =
    (∑ x, α x*reach x)*(∑ y, β y*work y) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _; ring

theorem quadratic_in_dyadic (J : ℕ) : ((J:ℝ)+1)^2 ≤ 3*(2:ℝ)^J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rcases J with _|J
    · norm_num
    rcases J with _|J
    · norm_num
    push_cast at ih ⊢
    rw [pow_succ (2:ℝ) (J+1+1)]
    have hJ : (0:ℝ) ≤ J := by positivity
    nlinarith [sq_nonneg (J:ℝ)]

theorem dyadic_joint_upper {K σ a C d : ℝ} (J : ℕ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hK : K ≤ C * (2 : ℝ) ^ J) (hσ : σ ≤ a * K + d * ((J : ℝ) + 1) ^ 2) :
    σ ≤ (a * C + 3 * d) * (2 : ℝ) ^ J := by
  nlinarith [mul_le_mul_of_nonneg_left hK ha,
    mul_le_mul_of_nonneg_left (quadratic_in_dyadic J) hd]
end A62U12
