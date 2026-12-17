/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Labels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! # Expanding the internal vertices of the paths -/

public section

namespace Lieb.Phase
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k b : ℕ}

/-- The matrix D may have arbitrary diagonal entries. -/
@[expose] noncomputable def scale (D : Matrix ι ι ℂ) (y : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => Real.sqrt (y i) * D i j * Real.sqrt (y j)

/-- The product of matrix entries along a path from i to j through the ordered intermediate
vertices. -/
@[expose] noncomputable def chain (D : Matrix ι ι ℂ) (i j : ι) (u : Fin k → ι) : ℂ :=
  ∏ t : Fin (k+1), D (Fin.cons (α := fun _ => ι) i u t) (Fin.snoc (α := fun _ => ι) u j t)

omit [Fintype ι] [DecidableEq ι] in
theorem chain_cons (D : Matrix ι ι ℂ) (i j h : ι) (u : Fin k → ι) :
    chain D i j (Fin.cons h u) = D i h * chain D h j u := by
  simp only [chain, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons,
    Fin.cons_zero, Fin.cons_succ]

theorem path_succ (C : Matrix ι ι ℂ) (z : ι → ℂ) (i j : ι) :
    path C z (k+1) i j = ∑ h, C i h * (2 * z h * path C z k h j) := by
  unfold path
  rw [pow_succ',
    Matrix.mul_assoc (diagonal _) C, Matrix.mul_apply]
  simp only [diagonal_mul]

theorem path_sum (D : Matrix ι ι ℂ) (y : ι → ℝ) (hy : ∀ i, 0 < y i) (z : ι → ℂ) (i j : ι) :
    path (scale D y) z k i j = Real.sqrt (y i) * (Real.sqrt (y j) : ℂ) *
      ∑ u : Fin k → ι, chain D i j u * ∏ t, (2 * (y (u t) : ℂ) * z (u t)) := by
  induction k generalizing i with
  | zero =>
    have hz : Fin.snoc (α := fun _ : Fin 1 => ι) default j 0 = j := Fin.snoc_last _ _
    simp [path, chain, scale, hz]
    ring
  | succ k ih =>
    rw [path_succ, ← (Fin.consEquiv (fun _ : Fin (k+1) => ι)).sum_comp,
      Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [ih]
    have hc (u : Fin k → ι) : (Fin.consEquiv (fun _ : Fin (k+1) => ι)) (h,u) = Fin.cons h u := rfl
    simp only [hc, chain_cons, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, mul_sum, scale, Matrix.of_apply]
    refine sum_congr rfl fun u _ => ?_
    have hu : (Real.sqrt (y h) : ℂ)^2 = y h := by
      exact_mod_cast Real.sq_sqrt (hy h).le
    rw [← hu]
    ring


open scoped ComplexConjugate
variable {m : Fin b → ℕ}

/-- The product of all path weights with the corresponding two endpoint factors. -/
@[expose] noncomputable def pathTerm (A : Fin b → ι → ℂ) (D : Matrix ι ι ℂ)
    (p q : Fin b → ι) (u : ∀ l, Fin (m l) → ι) :=
  ∏ l, A l (p l) * chain D (p l) (q l) (u l) * conj (A l (q l))

omit [DecidableEq ι] in
private theorem cancel_sqrt (x a c d w : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    x * (a / (Real.sqrt r : ℂ)) * (Real.sqrt r * (Real.sqrt s : ℂ) * w) *
      (c * (d / (Real.sqrt s : ℂ))) = x * w * c * (a * d) := by
  have h : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have g : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
  field_simp

theorem path_expand (D : Matrix ι ι ℂ) (y : ι → ℝ) (hy : ∀ i, 0 < y i) (z : ι → ℂ)
    (A : Fin b → ι → ℂ) {p q : Fin b → ι} (hp : Function.Injective p)
    (hq : Function.Injective q) (m : Fin b → ℕ) :
    outer A y z p * (∏ l, path (scale D y) z (m l) (p l) (q l)) *
      outer (fun l i => conj (A l i)) y z q =
    ∑ u : ∀ l, Fin (m l) → ι, pathTerm A D p q u * factors y z p q u := by
  classical
  simp only [outer, hp, hq, ite_true, ← prod_mul_distrib, path_sum D y hy,
    cancel_sqrt _ _ _ _ _ (hy _) (hy _), mul_sum, sum_mul]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  unfold pathTerm factors
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  ring

end Lieb.Phase
