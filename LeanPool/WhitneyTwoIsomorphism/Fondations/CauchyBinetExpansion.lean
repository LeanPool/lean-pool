/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Cauchy–Binet: expansion by index functions

The determinant expansion and product of sums give an identity over any
commutative ring, without ordering the intermediate index type. Repeated
columns vanish; grouping injective functions by their image is a later step.
See the mathematical discussion in THEOREMES.md, stage 057. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {m n : Type*} {R : Type*} [CommRing R]

/-- Expansion of a rectangular product determinant by column index functions. -/
theorem det_mul_eq_sum_indexFunctions [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ f : m → n,
      (A.submatrix id f).det * ∏ i : m, B (f i) i := by
  classical
  calc
    (A * B).det = ∑ σ : Equiv.Perm m,
        (↑↑(Equiv.Perm.sign σ) : R) *
          ∑ f : m → n, ∏ i : m, A (σ i) (f i) * B (f i) i := by
      rw [Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      apply congrArg (fun x : R => (↑↑(Equiv.Perm.sign σ) : R) * x)
      simpa only [Matrix.mul_apply] using
        (Fintype.prod_sum (fun (i : m) (j : n) => A (σ i) j * B j i))
    _ = ∑ f : m → n, ∑ σ : Equiv.Perm m,
        (↑↑(Equiv.Perm.sign σ) : R) *
          ∏ i : m, A (σ i) (f i) * B (f i) i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ f : m → n, (A.submatrix id f).det * ∏ i : m, B (f i) i := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Matrix.det_apply', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.prod_mul_distrib]
      exact (mul_assoc _ _ _).symm

/-- A noninjective choice of columns gives a zero determinant. -/
theorem det_submatrix_eq_zero_of_not_injective [Fintype m] [DecidableEq m]
    (A : Matrix m n R) (f : m → n) (hf : ¬ Function.Injective f) :
    (A.submatrix id f).det = 0 := by
  classical
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : m, i ≠ j ∧ f i = f j := by
    by_contra hn
    apply hf
    intro i j h
    by_contra hij
    exact hn ⟨i, j, hij, h⟩
  apply Matrix.det_zero_of_column_eq hij
  intro k
  change A k (f i) = A k (f j)
  rw [heq]

/-- Only injective column index functions contribute to the expansion. -/
theorem det_mul_eq_sum_injectiveIndexFunctions
    [Fintype m] [DecidableEq m] [Fintype n]
    [DecidablePred (fun f : m → n => Function.Injective f)]
    (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ f ∈ (Finset.univ : Finset (m → n)).filter
        (fun f => Function.Injective f),
      (A.submatrix id f).det * ∏ i : m, B (f i) i := by
  rw [det_mul_eq_sum_indexFunctions A B]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro f _ hf
  have hn : ¬ Function.Injective f := by
    intro h
    exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [det_submatrix_eq_zero_of_not_injective A f hn, zero_mul]

end Theorie.Reseaux
