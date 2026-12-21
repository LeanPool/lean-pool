/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.BPooling
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Poisson-uniformized phase clock: stochastic propagation plus any positive
Doob potential cancels before pooling. The Poisson series is summed in Lean. -/

@[expose] public section
noncomputable section
namespace A62U12
variable {X M : Type*} [Fintype X] [Fintype M]

theorem step_partitions (K : X → X → ℝ) (β : M → X → ℝ)
    (hk : ∀ x, ∑ y, K x y = 1) (hβ : ∀ x, ∑ m, β m x = 1) (n : ℕ) :
    ∀ x, ∑ m, step K n (β m) x = 1 := by
  induction n with
  | zero => exact hβ
  | succ n ih =>
    intro x; simp only [step,act]; rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ih,mul_one,hk]

theorem step_nonneg (K : X → X → ℝ) (v : X → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hv : ∀ x, 0 ≤ v x) (n : ℕ) : ∀ x, 0 ≤ step K n v x := by
  induction n with
  | zero => exact hv
  | succ n ih => intro x; exact Finset.sum_nonneg fun y _ => mul_nonneg (hK x y) (ih y)

/-- Poisson counting weight for exactly `n` events at parameter `t`. -/
def poissonW (t : ℝ) (n : ℕ) := Real.exp (-t) * (t^n / n.factorial)
theorem poissonW_sum (t : ℝ) : HasSum (poissonW t) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  exact h

theorem tilted_poisson_pool (K : X → X → ℝ) (β h : M → X → ℝ) (α : X → ℝ) (p : M → ℝ)
    (hk : ∀ x, ∑ y, K x y = 1) (hβ : ∀ x, ∑ m, β m x = 1)
    (hK0 : ∀ x y, 0 ≤ K x y) (hb0 : ∀ m x, 0 ≤ β m x)
    (ha : ∑ x, α x = 1) (ha0 : ∀ x, 0 ≤ α x)
    (hp : ∀ m, p m ≠ 0) (hh : ∀ m x, h m x ≠ 0)
    (t rate : ℝ) (ht : 0 ≤ t) (hrate : 0 ≤ rate) :
    (∑ m, p m * (Real.exp (-t) *
      ∑' n, poissonW (rate*t) n * (∑ x, (α x * h m x / p m) *
        step (tilt K (h m)) n (fun y => β m y / h m y) x))) = Real.exp (-t) := by
  let A (m : M) (n : ℕ) := ∑ x, α x * step K n (β m) x
  have h0 (m : M) (n : ℕ) : 0 ≤ A m n :=
    Finset.sum_nonneg fun x _ => mul_nonneg (ha0 x) (step_nonneg K _ hK0 (hb0 m) n x)
  have hsum (n : ℕ) : ∑ m, A m n = 1 := by
    simp only [A]; rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,step_partitions K β hk hβ,mul_one,ha]
  have h1 (m : M) (n : ℕ) : A m n ≤ 1 :=
    (Finset.single_le_sum (fun j _ => h0 j n) (Finset.mem_univ m)).trans_eq (hsum n)
  have hw (n : ℕ) : 0 ≤ poissonW (rate*t) n := by unfold poissonW; positivity
  have hS (m : M) : Summable (fun n => poissonW (rate*t) n * A m n) :=
    .of_nonneg_of_le (fun n => mul_nonneg (hw n) (h0 m n)) (fun n => mul_le_of_le_one_right (hw n)
      (h1 m n)) (poissonW_sum _).summable
  have hT := hasSum_sum (s:=Finset.univ) (fun (m : M) _ => (hS m).hasSum)
  simp only [← Finset.mul_sum,hsum,mul_one] at hT
  have hj (m : M) (n : ℕ) : (∑ x, (α x*h m x/p m)*step (tilt K (h m)) n (fun y => β m y/h m y) x)
      = A m n / p m := by
    apply (eq_div_iff (hp m)).mpr
    rw [mul_comm]; exact tilted_joint_weight K (h m) (β m) α _ (hp m) (hh m) n
  simp only [hj,mul_div_assoc',tsum_div_const]
  calc
    _ = Real.exp (-t) * ∑ m, ∑' n, poissonW (rate*t) n * A m n := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; field_simp [hp]
    _ = _ := by rw [hT.unique (poissonW_sum _),mul_one]
end A62U12
