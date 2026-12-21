/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzkNativePeakSeries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Geometric-root overlap for the literal killed semigroup: same full
diagonal escape, and geometric mean of the two reciprocal off-diagonal
rates. The estimate is pathwise Cauchy–Schwarz on powers, then on the
exponential series; it is not a Markov model for the observed color. -/

@[expose] public section
namespace U12B158
open A62U12.Flow A62U12.Ideal A62U12.Path Matrix NormedSpace Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.Operator Topology
noncomputable section


variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Geometric mean of each matrix entry and its transposed entry. -/
def rootMatrix (K : Mat B) : Mat B := fun i j=>Real.sqrt (K i j)*Real.sqrt (K j i)

/-- Entrywise upper bound by the geometric mean of two comparison matrices. -/
def rootBound (A K L : Mat B) : Prop :=
  ∀ i j,A i j≤Real.sqrt (K i j)*Real.sqrt (L i j)

omit [DecidableEq B] in
theorem root_bound_mul {A D K M L N : Mat B} (pD : positiveM D)
    (pK : positiveM K) (pM : positiveM M) (pL : positiveM L) (pN : positiveM N)
    (rA : rootBound A K L) (rD : rootBound D M N) :
    rootBound (A*D) (K*M) (L*N) := by
  intro i j
  simp only [Matrix.mul_apply]
  have e (x : B) :
      (Real.sqrt (K i x)*Real.sqrt (L i x))*(Real.sqrt (M x j)*Real.sqrt (N x j))=
      Real.sqrt (K i x*M x j)*Real.sqrt (L i x*N x j) := by
    rw [Real.sqrt_mul (pK i x),Real.sqrt_mul (pL i x)]
    ring
  refine (Finset.sum_le_sum (fun x _=>(mul_le_mul (rA i x) (rD x j) (pD x j)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (e x))).trans ?_
  exact Real.sum_sqrt_mul_sqrt_le Finset.univ (fun x=>mul_nonneg (pK i x) (pM x j))
    (fun x=>mul_nonneg (pL i x) (pN x j))

theorem matrix_pow_nonneg (K : Mat B) (p : positiveM K) (n : ℕ) : positiveM (K^n) := by
  induction n with
  | zero =>
    intro i j
    simp only [pow_zero,Matrix.one_apply]
    split <;> norm_num
  | succ n q =>
    rw [pow_succ]
    exact nonneg_compose q p

theorem root_powers (K : Mat B) (pK : positiveM K) (n : ℕ) :
    rootBound (rootMatrix K^n) (K^n) (Kᵀ^n) := by
  have pR : positiveM (rootMatrix K) := fun _ _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg
    _)
  have pT : positiveM Kᵀ := fun i j=>pK j i
  induction n with
  | zero =>
    intro i j
    simp only [pow_zero,Matrix.one_apply]
    split <;> norm_num
  | succ n h =>
    simp only [pow_succ]
    exact root_bound_mul pR (matrix_pow_nonneg _ pK n) pK
      (matrix_pow_nonneg _ pT n) pT h (fun _ _=>le_rfl)

theorem root_exp (K : Mat B) (pK : positiveM K) :
    rootBound (exp (rootMatrix K)) (exp K) (exp Kᵀ) := by
  intro i j
  let w (n : ℕ) := (n.factorial:ℝ)⁻¹
  let A (M : Mat B) (n : ℕ) := w n*(M^n) i j
  have hm (M : Mat B) : HasSum (A M) (exp M i j) := by
    exact Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂:=ℝ) M) i) j
  have np (M : Mat B) (p : positiveM M) (n : ℕ) : 0≤A M n :=
    mul_nonneg (by positivity) (matrix_pow_nonneg M p n i j)
  have pT : positiveM Kᵀ := fun i j=>pK j i
  have term (n : ℕ) : A (rootMatrix K) n≤Real.sqrt (A K n)*Real.sqrt (A Kᵀ n) := by
    have e : Real.sqrt (A K n)*Real.sqrt (A Kᵀ n)=
        w n*(Real.sqrt ((K^n) i j)*Real.sqrt ((Kᵀ^n) i j)) := by
      unfold A
      have p : 0≤w n := by unfold w;positivity
      rw [Real.sqrt_mul p,Real.sqrt_mul p]
      rw [show (Real.sqrt (w n)*Real.sqrt ((K^n) i j))*(Real.sqrt (w n)*Real.sqrt ((Kᵀ^n) i j)) =
          (Real.sqrt (w n))^2*(Real.sqrt ((K^n) i j)*Real.sqrt ((Kᵀ^n) i j)) by ring,
        Real.sq_sqrt p]
    rw [e]
    exact mul_le_mul_of_nonneg_left (root_powers K pK n i j) (by unfold w;positivity)
  have localSums (N : ℕ) : (∑ n ∈ Finset.range N,A (rootMatrix K) n)≤
      Real.sqrt (∑ n ∈ Finset.range N,A K n)*Real.sqrt (∑ n ∈ Finset.range N,A Kᵀ n) :=
    (Finset.sum_le_sum (fun n _=>term n)).trans (Real.sum_sqrt_mul_sqrt_le _ (np K pK) (np Kᵀ pT))
  exact le_of_tendsto_of_tendsto' (hm _).tendsto_sum_nat
    ((Real.continuous_sqrt.continuousAt.tendsto.comp (hm K).tendsto_sum_nat).mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp (hm Kᵀ).tendsto_sum_nat)) localSums

variable {E : Type*} [Fintype E] (P : Passage B E)

/-- Killed generator with off-diagonal rates replaced by their forward/reverse geometric means. -/
def killedRoot : Mat B := fun i j=>if i=j then killedQ P i j else
  Real.sqrt (P.q i j)*Real.sqrt (P.q j i)

theorem killedRoot_symmetric : (killedRoot P).IsSymm := by
  ext i j
  by_cases e : i=j
  · subst j;rfl
  · simp [killedRoot,Matrix.transpose_apply,e,Ne.symm e,mul_comm]

theorem root_shift_exact {Λ t : ℝ} (t0 : 0 ≤ t) (p : ∀ i, loss P i ≤ Λ) :
    rootMatrix (t • positiveShift P Λ)=t • (killedRoot P+Λ • 1) := by
  ext i j
  by_cases ij : i=j
  · subst j
    have np : 0≤(t • positiveShift P Λ) i i := mul_nonneg t0 (positiveShift_nn P Λ p i i)
    unfold rootMatrix
    rw [←pow_two,Real.sq_sqrt np]
    simp [positiveShift,killedRoot]
  · have ji := Ne.symm ij
    simp only [rootMatrix,killedRoot,positiveShift,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
      Matrix.one_apply,ite_eq_right ij,ite_eq_right ji,mul_zero,add_zero,killedQ,sub_zero]
    rw [Real.sqrt_mul t0,Real.sqrt_mul t0]
    rw [show (Real.sqrt t*Real.sqrt (P.q i j))*(Real.sqrt t*Real.sqrt (P.q j i)) =
          (Real.sqrt t)^2*(Real.sqrt (P.q i j)*Real.sqrt (P.q j i)) by ring,Real.sq_sqrt t0]

theorem killed_root_semigroup {t : ℝ} (t0 : 0 ≤ t) (i j : B) :
    0≤propM (killedRoot P) t i j ∧
    propM (killedRoot P) t i j≤Real.sqrt (propM (killedQ P) t i j)*
      Real.sqrt (propM (killedQ P) t j i) := by
  let Λ := ∑ i,loss P i
  have p (i : B) : loss P i≤Λ := Finset.single_le_sum
    (f:=loss P) (fun j _=>add_nonneg (Finset.sum_nonneg fun k _=>P.q0 j k)
      (Finset.sum_nonneg fun e _=>P.out0 j e)) (Finset.mem_univ i)
  let K := t • positiveShift P Λ
  have kp : positiveM K := fun i j=>mul_nonneg t0 (positiveShift_nn P Λ p i j)
  let a := Real.exp (t*Λ)
  have a0 : 0<a := Real.exp_pos _
  have eqK : (exp K : Mat B)=a • propM (killedQ P) t := by
    change exp (t • (killedQ P+Λ • 1))=_
    rw [smul_add,smul_smul,exp_shift]
    rfl
  have eqR : (exp (rootMatrix K) : Mat B)=a • propM (killedRoot P) t := by
    rw [root_shift_exact P t0 p,smul_add,smul_smul,exp_shift]
    rfl
  have nn : 0≤exp (rootMatrix K) i j := positive_exponential _ (fun _ _=>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) i j
  rw [eqR] at nn
  have ci := root_exp K kp i j
  rw [Matrix.exp_transpose,Matrix.transpose_apply,eqR,eqK] at ci
  change a*propM (killedRoot P) t i j≤
    Real.sqrt (a*propM (killedQ P) t i j)*Real.sqrt (a*propM (killedQ P) t j i) at ci
  rw [Real.sqrt_mul a0.le,Real.sqrt_mul a0.le] at ci
  rw [show ∀ x y : ℝ, (Real.sqrt a * x) * (Real.sqrt a*y)=(Real.sqrt a)^2*(x*y) by
    intro x y;ring,Real.sq_sqrt a0.le] at ci
  exact ⟨nonneg_of_mul_nonneg_right nn a0,le_of_mul_le_mul_left ci a0⟩

end
end U12B158
