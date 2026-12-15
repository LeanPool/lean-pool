/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DeterminantProductIntegral

/-! # Seam row cancellation -/

@[expose] public section

open scoped BigOperators

namespace C187.PassB

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem updateRow_det_swap_tied (L : Matrix ι ι ℝ) {a b : ι} (hab : a ≠ b)
    (htie : L a = L b) (v : ι → ℝ) :
    (L.updateRow a v).det = -(L.updateRow b v).det := by
  have hswap : (L.updateRow b v).submatrix (Equiv.swap a b) id = L.updateRow a v := by
    ext i j
    by_cases ha : i = a
    · subst i
      simp
    by_cases hb : i = b
    · subst i
      simp [hab, hab.symm, htie]
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb, Matrix.updateRow_ne ha, Matrix.updateRow_ne hb]
  rw [← hswap, Matrix.det_permute]
  simp [Equiv.Perm.sign_swap hab]

/-- On a tied pair of longitudinal rows, only replacements of those rows
survive, and their opposite signs give the transverse weight difference. -/
theorem sum_updateRow_det_on_tie (L : Matrix ι ι ℝ) {a b : ι} (hab : a ≠ b)
    (htie : L a = L b) (c : ι → ℝ) (v : ι → ι → ℝ) (hv : v a = v b) :
    (∑ i, (L.updateRow i (c i • v i)).det) =
      (c b - c a) * (L.updateRow b (v b)).det := by
  classical
  have hzero (i : ι) (ha : i ≠ a) (hb : i ≠ b) :
      (L.updateRow i (c i • v i)).det = 0 := by
    apply Matrix.det_zero_of_row_eq hab
    rw [Matrix.updateRow_ne ha.symm, Matrix.updateRow_ne hb.symm, htie]
  have hsum := Finset.sum_subset (s₁ := ({a, b} : Finset ι)) (s₂ := Finset.univ)
    (f := fun i => (L.updateRow i (c i • v i)).det) (Finset.subset_univ _) (by
      intro i _ hi
      have ha : i ≠ a := fun h => hi (by simp [h])
      have hb : i ≠ b := fun h => hi (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
      exact hzero i ha hb)
  rw [← hsum, Finset.sum_pair hab, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    hv, updateRow_det_swap_tied L hab htie]
  ring

/-- Factoring a common transverse amplitude at every row also applies after one row is replaced. -/
theorem det_updateRow_of_diagonal_mul (L : Matrix ι ι ℝ) (d : ι → ℝ) (p : ι)
    (v : ι → ℝ) :
    ((Matrix.diagonal d * L).updateRow p (d p • v)).det =
      (∏ i, d i) * (L.updateRow p v).det := by
  have hM : (Matrix.diagonal d * L).updateRow p (d p • v) =
      Matrix.diagonal d * L.updateRow p v := by
    ext i j
    by_cases h : i = p
    · subst i
      simp only [Matrix.updateRow_self, Matrix.diagonal_mul, Pi.smul_apply, smul_eq_mul]
    · simp only [Matrix.updateRow_ne h, Matrix.diagonal_mul]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal]

end

end C187.PassB
