/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Determinant product integral -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace C187.PassB

noncomputable section

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]
variable {μ : Measure A} [SigmaFinite μ]

private theorem det_by_rows (B : Matrix ι ι ℝ) :
    B.det = ∑ σ : Equiv.Perm ι, (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
      ∏ i, B i (σ i) := by
  simpa only [Matrix.transpose_apply] using
    (Matrix.det_transpose B).symm.trans (Matrix.det_apply' B.transpose)

/-- A determinant whose rows depend on independent coordinates is integrable
when every scalar row entry is integrable. -/
theorem integrable_rowDet (f : ι → ι → A → ℝ)
    (hf : ∀ i j, Integrable (f i j) μ) :
    Integrable (fun q : ι → A => (Matrix.of fun i j => f i j (q i)).det)
      (Measure.pi fun _ => μ) := by
  classical
  simp_rw [det_by_rows, Matrix.of_apply]
  exact integrable_finsetSum _ fun σ _ =>
    (Integrable.fintype_prod fun i => hf i (σ i)).const_mul _

/-- Integrating independent determinant rows gives the determinant of their integrals. -/
theorem integral_rowDet (f : ι → ι → A → ℝ)
    (hf : ∀ i j, Integrable (f i j) μ) :
    (∫ q : ι → A, (Matrix.of fun i j => f i j (q i)).det ∂(Measure.pi fun _ => μ)) =
      (Matrix.of fun i j => ∫ q, f i j q ∂μ).det := by
  classical
  simp_rw [det_by_rows, Matrix.of_apply]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]
  · exact fun σ _ => (Integrable.fintype_prod fun i => hf i (σ i)).const_mul _

variable {n : ℕ}

/-- The determinant marginal at a fixed row is obtained by integrating every other row. -/
theorem integral_rowDet_marginal (f : Fin (n + 1) → Fin (n + 1) → A → ℝ)
    (hf : ∀ i j, Integrable (f i j) μ) (p : Fin (n + 1)) (z : A) :
    (∫ q : Fin n → A, (Matrix.of fun i j => f i j (Fin.insertNth (α := fun _ => A) p z q i)).det
      ∂(Measure.pi fun _ => μ)) =
      (Matrix.updateRow (Matrix.of fun i j => ∫ q, f i j q ∂μ) p (fun j => f p j z)).det := by
  classical
  simp_rw [det_by_rows]
  have hreindex (σ : Equiv.Perm (Fin (n + 1))) (q : Fin n → A) :
      (∏ i, f i (σ i) (Fin.insertNth (α := fun _ => A) p z q i)) =
        f p (σ p) z * ∏ i : Fin n, f (p.succAbove i) (σ (p.succAbove i)) (q i) := by
    rw [p.prod_univ_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp only [Matrix.of_apply, hreindex]
  rw [integral_finsetSum Finset.univ]
  · congr 1
    ext σ
    rw [integral_const_mul, integral_const_mul, integral_fintype_prod_eq_prod,
      p.prod_univ_succAbove]
    simp only [Matrix.updateRow_self, Matrix.updateRow_ne (Fin.succAbove_ne _ _), Matrix.of_apply]
  · intro σ _
    exact ((Integrable.fintype_prod fun i : Fin n =>
      hf (p.succAbove i) (σ (p.succAbove i))).const_mul _).const_mul _

end

end C187.PassB
