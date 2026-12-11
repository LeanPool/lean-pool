/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Simultaneous polynomial readback on two real adjacency spectra

This adapter constructs the polynomial directly, without a dependency on
the packaged Lagrange-interpolation library.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial

namespace C173.Call39

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]
variable {A : Matrix ι ι ℝ} {B : Matrix η η ℝ}

/-- The union of the distinct real eigenvalues of the two matrices,
independent of their sizes or any equality between their spectra. -/
def spectralNodes (hA : A.IsHermitian) (hB : B.IsHermitian) : Finset ℝ := by
  classical
  exact Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues

/-- Lagrange polynomial evaluated on both adjacency matrices. The values
are prescribed on the entire union, irrespective of multiplicities. -/
def spectralPolynomial (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    Polynomial ℝ := by
  classical
  exact ∑ z ∈ spectralNodes hA hB, C (f z) *
    ∏ t ∈ (spectralNodes hA hB).erase z, (X-C t) * C ((z-t)⁻¹)

private theorem eval_spectralPolynomial (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ spectralNodes hA hB) :
    (spectralPolynomial hA hB f).eval x = f x := by
  classical
  unfold spectralPolynomial
  change evalRingHom x (∑ z ∈ spectralNodes hA hB, C (f z) *
    ∏ t ∈ (spectralNodes hA hB).erase z, (X-C t) * C ((z-t)⁻¹)) = f x
  simp only [map_sum, map_mul, map_prod, map_sub]
  simp only [coe_evalRingHom, eval_C, eval_X]
  rw [Finset.sum_eq_single_of_mem x hx]
  · have hprod : (∏ t ∈ (spectralNodes hA hB).erase x, (x-t)*(x-t)⁻¹) = 1 := by
      apply Finset.prod_eq_one
      intro t ht
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm)
    rw [hprod, mul_one]
  · intro z hz hzx
    have hmem : x ∈ (spectralNodes hA hB).erase z := Finset.mem_erase.mpr ⟨Ne.symm hzx,hx⟩
    rw [Finset.prod_eq_zero hmem (by simp), mul_zero]

private theorem spectralPolynomial_eq_cfc (hA : A.IsHermitian) (p : Polynomial ℝ)
    (f : ℝ → ℝ) (he : ∀ i, p.eval (hA.eigenvalues i) = f (hA.eigenvalues i)) :
    Polynomial.aeval A p = hA.cfc f := by
  rw [← cfc_polynomial p A hA.isSelfAdjoint, hA.cfc_eq]
  have h : (RCLike.ofReal ∘ p.eval ∘ hA.eigenvalues : ι → ℝ) =
      RCLike.ofReal ∘ f ∘ hA.eigenvalues := by
    funext i
    exact congrArg RCLike.ofReal (he i)
  simp only [Matrix.IsHermitian.cfc, h]

/-- One actual polynomial evaluates to the specified eigenvalue function
on both matrices, with no assumption that the graphs are cospectral. -/
theorem common_spectralPolynomial (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) :
    Polynomial.aeval A (spectralPolynomial hA hB f) = hA.cfc f ∧
    Polynomial.aeval B (spectralPolynomial hA hB f) = hB.cfc f := by
  classical
  constructor
  · apply spectralPolynomial_eq_cfc hA
    intro i
    exact eval_spectralPolynomial hA hB f
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · apply spectralPolynomial_eq_cfc hB
    intro i
    exact eval_spectralPolynomial hA hB f
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end C173.Call39
