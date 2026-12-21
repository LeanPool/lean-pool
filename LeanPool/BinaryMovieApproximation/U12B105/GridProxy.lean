/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzuRivalLaw
public import LeanPool.BinaryMovieApproximation.A62U12.NUniformClock

/-! Native uniform grid skeleton and its actual Poissonized matrix
semigroup. The exit cap comes from true sampled transition probabilities. -/

@[expose] public section
namespace U12B105
open A62U12 A62U12.Flow A62U12.Path A62U12.Ideal Matrix NormedSpace
open scoped Matrix.Norms.Operator ENNReal
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)

/-- Transition matrix of the rival after one sampling interval of length `h`. -/
def sampledKernel (h : ℝ) : Mat X := propM (generatorQ C) h

/-- Generator of the sampled chain run on a Poisson clock with mean spacing `h`. -/
def retimedGenerator (h : ℝ) : Mat X := h⁻¹ • (sampledKernel C h-1)

/-- Off-diagonal rate obtained by dividing the sampled transition probability by the step
length. -/
def retimedRate (h : ℝ) (i j : X) : ℝ :=
  if i=j then 0 else sampledKernel C h i j/h

theorem unit_grid_step (h a : ℝ) (i j : X) :
    (rivalSkeleton C).step (some (a,i)) (a+h) j=ENNReal.ofReal (sampledKernel C h i j) := by
  change ENNReal.ofReal (propM (generatorQ C) (a+h-a) i j)=_
  rw [show a+h-a=h by ring]
  rfl

theorem retimed_rate_nonneg {h : ℝ} (hh : 0 < h) (i j : X) : 0≤retimedRate C h i j := by
  unfold retimedRate
  split
  · rfl
  · exact div_nonneg ((native_flow C h hh.le i).1 j) hh.le

theorem retimed_exit_exact {h : ℝ} (hh : 0 ≤ h) (i : X) :
    (∑ j,retimedRate C h i j)=(1-sampledKernel C h i i)/h := by
  have e (j : X) : retimedRate C h i j =
      (sampledKernel C h i j-(if i=j then sampledKernel C h i i else 0))/h := by
    by_cases p : i=j
    · subst j; simp [retimedRate]
    · simp [retimedRate,p]
  simp_rw [e]
  have row : (∑ j,sampledKernel C h i j)=1 := (native_flow C h hh i).2.1
  simp only [←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,row]

theorem retimed_exit_cap {h : ℝ} (hh : 0 < h) (i : X) :
    (∑ j,retimedRate C h i j)≤min (1/h) (exits C i) := by
  rw [retimed_exit_exact C hh.le i]
  apply le_min
  · exact div_le_div_of_nonneg_right (sub_le_self _ ((native_flow C h hh.le i).1 i)) hh.le
  · apply (div_le_iff₀ hh).mpr
    have z := no_jump_floor C hh.le i
    change 1-h*exits C i ≤ sampledKernel C h i i at z
    nlinarith

theorem retimed_generator_entry {h : ℝ} (hh : 0 < h) (i j : X) :
    retimedGenerator C h i j=retimedRate C h i j-
      (if i=j then ∑ z,retimedRate C h i z else 0) := by
  rw [retimed_exit_exact C hh.le i]
  by_cases d : i=j
  · subst j
    simp only [retimedGenerator,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply_eq,
      retimedRate,ite_true,zero_sub]
    rw [div_eq_mul_inv];ring
  · simp only [retimedGenerator,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
      Matrix.one_apply_ne d,
      retimedRate,d,ite_false,sub_zero]
    rw [div_eq_mul_inv,mul_comm]

theorem retimed_generator_sums {h : ℝ} (hh : 0 < h) (i : X) :
    (∑ j,retimedGenerator C h i j)=0 ∧ (∑ j,C.π j*retimedGenerator C h j i)=0 := by
  have hP (a b : X) : retimedGenerator C h a b =
      h⁻¹*(sampledKernel C h a b-(if a=b then 1 else
        0)) := by simp [retimedGenerator,Matrix.one_apply]
  have row : (∑ j,sampledKernel C h i j)=1 := (native_flow C h hh.le i).2.1
  have station : (∑ j,C.π j*sampledKernel C h j i)=C.π i := (native_flow C h hh.le i).2.2
  constructor
  · simp only [hP,← Finset.mul_sum,Finset.sum_sub_distrib,row,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,
      sub_self,mul_zero]
  · simp only [hP,mul_left_comm (C.π _),←Finset.mul_sum,mul_sub,mul_ite,mul_zero,mul_one,
      Finset.sum_sub_distrib,station,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring

theorem sampled_kernel_power (h : ℝ) (n : ℕ) :
    sampledKernel C h^n=propM (generatorQ C) ((n:ℝ)*h) := by
  induction n with
  | zero => simp [propM]
  | succ n ih =>
    rw [pow_succ,ih]
    change exp (((n:ℝ)*h) • generatorQ C)*exp (h • generatorQ C)=
      exp ((((n+1:ℕ):ℝ)*h) • generatorQ C)
    rw [←exp_time_add]
    push_cast
    rw [add_mul,one_mul]

theorem shifted_matrix_poisson (P : Mat X) (u : ℝ) (i j : X) :
    HasSum (fun n : ℕ=>poissonW u n * (P^n) i j)
      (exp (u • (P-1)) i j) := by
  have H := exp_series_hasSum_exp' (𝕂:=ℝ) (u • P)
  have row := (Pi.hasSum.mp (Pi.hasSum.mp H i) j).mul_left (Real.exp (-u))
  rw [show u • (P-1)=u • P+(-u) • (1 : Mat X) by rw [smul_sub,sub_eq_add_neg,neg_smul],exp_shift]
  rw [Matrix.smul_apply, smul_eq_mul]
  convert row using 1
  · funext n
    simp only [poissonW, smul_pow, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  · rfl

/-- Exact Poisson mixture of the real sampled semigroup powers. No independent
sign or ad hoc transition is used for the rival. -/
theorem retimed_hasSum (h t : ℝ) (i j : X) :
    HasSum (fun n : ℕ=>poissonW (t/h) n * propM (generatorQ C) ((n:ℝ)*h) i j)
      (propM (retimedGenerator C h) t i j) := by
  have e : t • retimedGenerator C h=(t/h) • (sampledKernel C h-1) := by
    rw [retimedGenerator,smul_smul,div_eq_mul_inv]
  change HasSum _ (exp (t • retimedGenerator C h) i j)
  rw [e]
  simp_rw [←sampled_kernel_power C h]
  exact shifted_matrix_poisson (sampledKernel C h) (t/h) i j

theorem retimed_transition (h t : ℝ) (i j : X) :
    propM (retimedGenerator C h) t i j=
      ∑' n : ℕ,poissonW (t/h) n * propM (generatorQ C) ((n:ℝ)*h) i j :=
  (retimed_hasSum C h t i j).tsum_eq.symm

end
end U12B105
