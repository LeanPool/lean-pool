/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Finite-feature Andréief before removing the order of the mode labels.
The functions need only pairwise integrable products; no determinant equality is assumed. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ComplexConjugate BigOperators
namespace C182Fredholm
variable {X J : Type*} [MeasurableSpace X] [Fintype J]

/-- The finite feature kernel formed by summing over the feature index. -/
def kernel (φ : J → X → ℂ) (x y : X) : ℂ := ∑ j, conj (φ j x) * φ j y

/-- The matrix of integrals of pairs of feature functions. -/
def gramMatrix (μ : Measure X) (φ : J → X → ℂ) : Matrix J J ℂ :=
  Matrix.of fun i j => ∫ x, φ i x * conj (φ j x) ∂μ

/-- The determinant of the kernel evaluated on a finite configuration. -/
def corr (K : X → X → ℂ) {n : ℕ} (p : Fin n → X) :=
  (Matrix.of fun i j => K (p i) (p j)).det

private def term (φ : J → X → ℂ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → J)
    (p : Fin n → X) : ℂ :=
  ∏ i, φ (f i) (p i) * conj (φ (f (σ.symm i)) (p i))

omit [MeasurableSpace X] [Fintype J] in
private theorem term_reindex (φ : J → X → ℂ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → J)
    (p : Fin n → X) : (∏ i, conj (φ (f i) (p (σ i))) * φ (f i) (p i)) = term φ σ f p := by
  simp only [term, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  simpa using Equiv.prod_comp σ (fun j => conj (φ (f (σ.symm j)) (p j)))

omit [MeasurableSpace X] in
private theorem corr_expand (φ : J → X → ℂ) {n : ℕ} (p : Fin n → X) :
    corr (kernel φ) p =
      ∑ f : Fin n → J, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * term φ σ f p := by
  classical
  simp only [corr, Matrix.det_apply', Matrix.of_apply, kernel, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, term_reindex]
  rw [Finset.sum_comm]

omit [Fintype J] in
private theorem term_integrable (μ : Measure X) [SigmaFinite μ] (φ : J → X → ℂ)
    (hφ : ∀ i j, Integrable (fun x => φ i x * conj (φ j x)) μ)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → J) :
    Integrable (term φ σ f) (Measure.pi fun _ => μ) :=
  Integrable.fintype_prod (fun i => hφ (f i) (f (σ.symm i)))

omit [Fintype J] in
private theorem term_integral (μ : Measure X) [SigmaFinite μ] (φ : J → X → ℂ)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → J) :
    (∫ p, term φ σ f p ∂Measure.pi (fun _ => μ)) =
      ∏ i, gramMatrix μ φ (f (σ i)) (f i) := by
  calc
    _ = ∏ i, gramMatrix μ φ (f i) (f (σ.symm i)) :=
      integral_fintype_prod_eq_prod (fun i x => φ (f i) x * conj (φ (f (σ.symm i)) x))
    _ = _ := by simpa using (Equiv.prod_comp σ (fun i => gramMatrix μ φ (f i) (f (σ.symm i)))).symm

/-- Ordered label expansion, valid even at orders above the number of features. -/
theorem integrated_ordered_gram (μ : Measure X) [SigmaFinite μ] (φ : J → X → ℂ)
    (hφ : ∀ i j, Integrable (fun x => φ i x * conj (φ j x)) μ) (n : ℕ) :
    Integrable (corr (kernel φ) (n := n)) (Measure.pi fun _ => μ) ∧
    (∫ p : Fin n → X, corr (kernel φ) p ∂Measure.pi (fun _ => μ)) =
      ∑ f : Fin n → J, ((gramMatrix μ φ).submatrix f f).det := by
  classical
  have he := funext (corr_expand φ (n := n))
  rw [he]
  have hi (f : Fin n → J) (σ : Equiv.Perm (Fin n)) :=
    (term_integrable μ φ hφ σ f).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hf (f : Fin n → J) := integrable_finsetSum Finset.univ (fun σ _ => hi f σ)
  constructor
  · exact integrable_finsetSum Finset.univ (fun f _ => hf f)
  · rw [integral_finsetSum _ (fun f _ => hf f)]
    apply Finset.sum_congr rfl
    intro f _
    rw [integral_finsetSum _ (fun σ _ => hi f σ)]
    simp only [integral_const_mul, term_integral, Matrix.det_apply', Matrix.submatrix_apply]
end C182Fredholm
