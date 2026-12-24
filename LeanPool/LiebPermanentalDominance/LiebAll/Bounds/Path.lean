/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Phase
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity

/-!
# Simultaneous contraction of the paths in a cycle expansion

A path with r internal vertices contributes r+1 copies of the compressed
matrix C and r diagonal factors of modulus two. Taking the tensor product
allows arbitrary constraints coupling the initial endpoints, and likewise
for the final endpoints.
-/

public section

namespace Lieb.Phase
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ}

/-- The squared Euclidean norm used in the matrix operator bound. -/
@[expose] noncomputable def energy (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

omit [DecidableEq ι] in
theorem energy_nonneg (x : ι → ℂ) : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _

/-- The squared-norm formulation of an operator norm bound by M. -/
@[expose] def Bounded (C : Matrix ι ι ℂ) (M : ℝ) : Prop :=
  ∀ x, energy (C *ᵥ x) ≤ M^2 * energy x

omit [DecidableEq ι] in
theorem Bounded.mul {C D : Matrix ι ι ℂ} {M N : ℝ} (hC : Bounded C M) (hD : Bounded D N) :
    Bounded (C * D) (M*N) := by
  intro x
  rw [← mulVec_mulVec, mul_pow, mul_assoc]
  exact (hC _).trans (mul_le_mul_of_nonneg_left (hD _) (sq_nonneg _))

theorem Bounded.diagonal {d : ι → ℂ} {M : ℝ} (hd : ∀ i, ‖d i‖ ≤ M) :
    Bounded (Matrix.diagonal d) M := by
  intro x
  unfold energy
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)

omit [DecidableEq ι] in
theorem Bounded.bilinear {C : Matrix ι ι ℂ} {M : ℝ} (hC : Bounded C M) (hm : 0 ≤ M)
    (x y : ι → ℂ) (he : energy y = energy x) :
    ‖∑ i, ∑ j, x i * C i j * y j‖ ≤ M * energy x := by
  have h : (∑ i, ∑ j, x i * C i j * y j) = ∑ i, x i * (C *ᵥ y) i := by
    simp only [mulVec, dotProduct, mul_sum, mul_assoc]
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  change Real.sqrt (energy x) * Real.sqrt (energy (C *ᵥ y)) ≤ _
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC y)) (Real.sqrt_nonneg _)).trans
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm, mul_left_comm,
    Real.mul_self_sqrt (energy_nonneg _)]

/-- The matrix whose entries sum path products with the inserted diagonal phase weights. -/
@[expose] noncomputable def path (C : Matrix ι ι ℂ) (z : ι → ℂ) (k : ℕ) : Matrix ι ι ℂ :=
  C * (Matrix.diagonal (fun i => 2 * z i) * C)^k

theorem Bounded.path {C : Matrix ι ι ℂ} {M : ℝ} (hC : Bounded C (M / 2))
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ = 1) (k : ℕ) :
    Bounded (Phase.path C z k) (M^(k+1)/2) := by
  have hd : Bounded (Matrix.diagonal (fun i => 2 * z i)) 2 := by
    apply Bounded.diagonal
    intro i; rw [norm_mul, hz]; norm_num
  induction k with
  | zero => simpa [Phase.path] using hC
  | succ k ih =>
    have h := ih.mul (hd.mul hC)
    rw [show M^(k+1)/2 * (2 * (M/2)) = M^(k+1+1)/2 by ring] at h
    simpa only [Phase.path, pow_succ _ (k+1), pow_succ _ k, mul_assoc] using h

/-- The coordinatewise tensor product of a family of matrices. -/
@[expose] noncomputable def tensor (C : Fin b → Matrix ι ι ℂ) :
    Matrix (Fin b → ι) (Fin b → ι) ℂ := Matrix.of fun x y => ∏ i, C i (x i) (y i)

omit [DecidableEq ι] in
theorem energy_cons (x : (Fin (b + 1) → ι) → ℂ) :
    energy x = ∑ i : ι, energy (fun t : Fin b → ι => x (Fin.cons i t)) := by
  rw [energy, ← (Fin.consEquiv (fun _ : Fin (b+1) => ι)).sum_comp, Fintype.sum_prod_type]
  rfl

omit [DecidableEq ι] in
theorem tensor_cons (C : Fin (b + 1) → Matrix ι ι ℂ) (x : (Fin (b + 1) → ι) → ℂ)
    (i : ι) (t : Fin b → ι) :
    (tensor C *ᵥ x) (Fin.cons i t) =
      (C 0 *ᵥ fun j => (tensor (fun k => C k.succ) *ᵥ fun u => x (Fin.cons j u)) t) i := by
  rw [mulVec, dotProduct, ← (Fin.consEquiv (fun _ : Fin (b+1) => ι)).sum_comp,
    Fintype.sum_prod_type]
  simp only [Matrix.mulVec, dotProduct, tensor, Matrix.of_apply, Fin.prod_univ_succ,
    Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_sum, mul_assoc]

omit [DecidableEq ι] in
theorem tensor_bound (C : Fin b → Matrix ι ι ℂ) (M : Fin b → ℝ)
    (h : ∀ i, Bounded (C i) (M i)) : Bounded (tensor C) (∏ i, M i) := by
  induction b with
  | zero =>
    intro x
    simp [energy, mulVec, dotProduct, tensor]
  | succ b ih =>
    intro x
    let v := fun (j : ι) (u : Fin b → ι) => x (Fin.cons j u)
    let D := tensor (fun k : Fin b => C k.succ)
    let z := fun (t : Fin b → ι) (j : ι) => (D *ᵥ v j) t
    have hsum : energy (tensor C *ᵥ x) = ∑ t, energy (C 0 *ᵥ z t) := by
      rw [energy_cons]
      simp only [energy, tensor_cons]
      rw [sum_comm]
    have he : ∑ t, energy (z t) = ∑ j, energy (D *ᵥ v j) := by
      unfold energy z
      rw [sum_comm]
    rw [hsum, Fin.prod_univ_succ, mul_pow, mul_assoc]
    refine (sum_le_sum fun t _ => h 0 (z t)).trans ?_
    rw [← mul_sum, he, energy_cons x]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [mul_sum]
    exact sum_le_sum fun j _ => ih (fun k => C k.succ) (fun k => M k.succ)
      (fun k => h k.succ) (v j)

/-- Product of the path norms, with one factor of one half per long cycle. -/
theorem paths_bound {C : Matrix ι ι ℂ} {M : ℝ} (hC : Bounded C (M / 2)) (hm : 0 ≤ M)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ = 1) (k : Fin b → ℕ)
    (x y : (Fin b → ι) → ℂ) (he : energy y = energy x) :
    ‖∑ i, ∑ j, x i * (∏ l, path C z (k l) (i l) (j l)) * y j‖ ≤
      (M ^ (∑ l, (k l + 1)) / 2^b) * energy x := by
  have ht := tensor_bound (fun l => path C z (k l)) (fun l => M^(k l+1)/2)
    (fun l => hC.path hz _)
  have hu := ht.bilinear (prod_nonneg fun _ _ => by positivity) x y he
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum] at hu
  exact hu

end Lieb.Phase
