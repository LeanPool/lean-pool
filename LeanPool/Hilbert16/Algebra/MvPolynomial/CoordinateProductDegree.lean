/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Algebra.MvPolynomial.AffineSpecializationDegree
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Exact degree of a product of coordinate linear factors, as used for the height
products in source §2.3, lines 219–220. -/

@[expose] public section

namespace MvPolynomial

/-- A product of `n` monic linear factors in one coordinate has total degree `n`.
Source: source §2.3, lines 219–220, elementary expansion of the height products.
The product bound gives the upper bound. Substituting the univariate variable for every
coordinate gives a monic product of degree `n`, so affine specialization gives the lower bound.
No distinctness assumption on the constants is needed. -/
theorem totalDegree_prod_X_sub_C {R σ ι : Type*} [CommRing R] [Nontrivial R]
    (t : Finset ι) (i : σ) (r : ι → R) :
    (∏ j ∈ t, (X i - C (r j) : MvPolynomial σ R)).totalDegree = t.card := by
  classical
  apply le_antisymm
  · apply (totalDegree_finsetProd _ _).trans
    simpa using Finset.sum_le_sum (s := t) (g := fun _ ↦ 1)
      (fun j _ ↦ (totalDegree_sub_C_le (X i) (r j)).trans (by simp))
  · have h := natDegree_eval₂_le_totalDegree
      (∏ j ∈ t, (X i - C (r j) : MvPolynomial σ R))
      (fun _ ↦ Polynomial.X) (fun _ ↦ by simp)
    change ((eval₂Hom Polynomial.C (fun _ : σ ↦ Polynomial.X)) _).natDegree ≤ _ at h
    simpa [map_prod, Polynomial.natDegree_prod_of_monic,
      Polynomial.monic_X_sub_C, Polynomial.natDegree_X_sub_C] using h

end MvPolynomial
