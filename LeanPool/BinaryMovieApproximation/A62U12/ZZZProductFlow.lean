/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZXPoissonFlow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The independent product transition row is the analytic exponential of
the sum of the actual one-coordinate tensor generators. -/

@[expose] public section
noncomputable section



namespace A62U12.Flow
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
/-- Product state with one component in each indexed state space. -/
abbrev Joint (S : I → Type*) := (i : I) → S i
/-- Entrywise product kernel on the joint state space, one factor per coordinate. -/
def tensor (A : (i : I) → Mat (S i)) : Mat (Joint S) := fun x y => ∏ i,A i (x i) (y i)
omit [∀ i : I, DecidableEq (S i)] in
theorem tensor_mul (A B : (i : I) → Mat (S i)) :
    tensor A*tensor B=tensor (fun i => A i * B i) := by
  ext x y;simp only [Matrix.mul_apply,tensor,←Finset.prod_mul_distrib,Fintype.prod_sum]
omit [DecidableEq I] [∀ i : I, Fintype (S i)] in
theorem tensor_one : tensor (fun i => (1 : Mat (S i)))=1 := by
  ext x y
  by_cases h : x=y
  · subst y;simp [tensor]
  · obtain ⟨i,hi⟩ : ∃ i,x i≠y i := by by_contra! same;exact h (funext same)
    rw [Matrix.one_apply_ne h];apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.one_apply_ne hi
/-- Lift a matrix to one coordinate, with identity transitions on all other coordinates. -/
def solo (i : I) (A : Mat (S i)) : Mat (Joint S) :=
  tensor (Function.update (fun j => (1 : Mat (S j))) i A)
omit [∀ i : I, Fintype (S i)] in
theorem solo_entry (i : I) (A : Mat (S i)) (x y : Joint S) :
    solo i A x y = A (x i) (y i) * ∏ j ∈ Finset.univ.erase i, (1 : Mat (S j)) (x j) (y j) := by
  unfold solo tensor;
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1; apply Finset.prod_congr rfl; intro j hj;
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
/-- Ring homomorphism embedding one coordinate matrix into the joint state matrix algebra. -/
def soloHom (i : I) : Mat (S i) →+* Mat (Joint S) where
  toFun := solo i
  map_one' := by simpa [solo] using (tensor_one (S:=S))
  map_zero' := by ext x y; simp [solo_entry]
  map_add' A B := by ext x y; simp [solo_entry,Matrix.add_apply,add_mul]
  map_mul' A B := by
    unfold solo;rw [tensor_mul];congr 1;funext j
    by_cases h : j=i
    · subst j;simp
    · simp [Function.update_of_ne h]
theorem exp_solo (i : I) (A : Mat (S i)) : exp (solo i A)=solo i (exp A) := by
  apply (map_exp (soloHom i) _ A).symm
  apply continuous_matrix;intro x y;change Continuous (fun A : Mat (S i) => solo i A x y)
  simp only [solo_entry];fun_prop
omit [∀ i : I, Fintype (S i)] in
theorem solo_smul (i : I) (t : ℝ) (A : Mat (S i)) : t • solo i A=solo i (t • A) := by
  ext x y;simp [solo_entry,Matrix.smul_apply,mul_assoc]
theorem solo_comm {i j : I} (ne : i ≠ j) (A : Mat (S i)) (B : Mat (S j)) :
    Commute (solo i A) (solo j B) := by
  change _*_=_*_;unfold solo;rw [tensor_mul,tensor_mul];congr 1;funext k
  by_cases hi : k=i
  · subst k;simp [Function.update_of_ne ne]
  · simp [Function.update_of_ne hi]
theorem exp_tensor_sum (A : (i : I) → Mat (S i)) (U : Finset I) :
    exp (∑ i ∈ U,solo i (A i))=tensor (fun i => if i∈U then exp (A i) else 1) := by
  induction U using Finset.induction_on with
  | empty => simp [tensor_one]
  | @insert i U hi ih =>
    have c : Commute (solo i (A i)) (∑ j ∈ U,solo j (A j)) :=
      Commute.sum_right _ _ _ (fun j hj => solo_comm (i:=i) (j:=j) (fun e => hi (e.symm ▸ hj)) ..)
    rw [Finset.sum_insert hi, Matrix.exp_add_of_commute _ _ c, exp_solo, ih, solo, tensor_mul]
    congr 1;funext j
    by_cases e : j=i
    · subst j;simp [hi]
    · simp [e,Function.update_of_ne]
theorem product_kernel (A : (i : I) → Mat (S i)) (t : ℝ) :
    exp (t • (∑ i,solo i (A i))) = tensor (fun i => exp (t • A i)) := by
  simp only [Finset.smul_sum,solo_smul,exp_tensor_sum,Finset.mem_univ,ite_true]
theorem product_start (A : (i : I) → Mat (S i)) (a : (i : I) → S i → ℝ) (y : Joint S) (t : ℝ) :
    (∑ x : Joint S,(∏ i,a i (x i))*exp (t • (∑ i,solo i (A i))) x y)=
      ∏ i,∑ z,a i z*exp (t • A i) z (y i) := by
  simp only [product_kernel,tensor,←Finset.prod_mul_distrib,Fintype.prod_sum]
end A62U12.Flow
