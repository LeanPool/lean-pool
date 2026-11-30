/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Algebra.MvPolynomial.LagrangeDegreeBounds

/-! Ordinary tensor Lagrange indicators, source §2.3 line 227.
DAG node `G04I_TensorIndicator`. The bases are unsquared. -/

@[expose] public section

noncomputable section
namespace Hilbert16

/-- The tensor formula interpolates arbitrary membership values on finite horizontal rows
and has degree at most the sum of the two basis degree bounds.
Source: §2.3 line 227. Proof: evaluation commutes with each coordinate lift. At a grid
point, the outer sum collapses to its row and the inner sum to its abscissa by the
Lagrange self/other identities. Each row basis has degree at most its cardinality minus
one, and the outer basis has degree at most n-1. Coordinate lifting does not increase
degree, constant coefficients contribute zero, products add bounds and sums preserve
them. Empty rows and n=0 contribute zero and cause no exception to the bound.
-/
theorem tensorLagrangeIndicator {n m : ℕ} (c : Fin n → ℝ) (R : Fin n → Finset ℝ)
    (hc : Function.Injective c) (hR : ∀ i, (R i).card ≤ m) (E : Set (ℝ × ℝ)) :
    letI : DecidablePred (fun p : ℝ × ℝ ↦ p ∈ E) := fun _ ↦ Classical.propDecidable _
    let P : MvPolynomial (Fin 2) ℝ := ∑ i : Fin n,
      (Lagrange.basis Finset.univ c i).eval₂ MvPolynomial.C (MvPolynomial.X 1) *
        ∑ x ∈ R i, MvPolynomial.C (if (x, c i) ∈ E then (1 : ℝ) else 0) *
          (Lagrange.basis (R i) id x).eval₂ MvPolynomial.C (MvPolynomial.X 0)
    (∀ i x, x ∈ R i →
      MvPolynomial.eval (fun j : Fin 2 ↦ if j = 0 then x else c i) P =
        if (x, c i) ∈ E then 1 else 0) ∧ P.totalDegree ≤ (n - 1) + (m - 1) := by
  classical
  dsimp only
  have heval (p : Polynomial ℝ) (i : Fin 2) (z : Fin 2 → ℝ) :
      MvPolynomial.eval z (p.eval₂ MvPolynomial.C (MvPolynomial.X i)) = p.eval (z i) := by
    have hcomp : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℝ := by
      ext a
      simp
    rw [Polynomial.hom_eval₂, hcomp, MvPolynomial.eval_X]
    rfl
  constructor
  · intro i x hx
    simp only [map_sum, map_mul, MvPolynomial.eval_C, heval,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self hc.injOn (Finset.mem_univ i), one_mul]
      rw [Finset.sum_eq_single x]
      · have hself : (Lagrange.basis (R i) id x).eval x = 1 :=
          Lagrange.eval_basis_self Function.injective_id.injOn hx
        rw [hself, mul_one]
      · intro y hy hyx
        have hother : (Lagrange.basis (R i) id y).eval x = 0 :=
          Lagrange.eval_basis_of_ne (v := id) hyx hx
        rw [hother, mul_zero]
      · exact fun h ↦ (h hx).elim
    · intro k hk hki
      rw [Lagrange.eval_basis_of_ne hki (Finset.mem_univ i), zero_mul]
    · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    have hout := (MvPolynomial.totalDegree_univariateLift_le
      (Lagrange.basis Finset.univ c i) (1 : Fin 2)).trans
      (lagrangeBasis_degree_le Finset.univ c i hi)
    simp only [Finset.card_univ, Fintype.card_fin] at hout
    apply (MvPolynomial.totalDegree_mul _ _).trans
    apply Nat.add_le_add hout
    apply MvPolynomial.totalDegree_finsetSum_le
    intro x hx
    have hin := (MvPolynomial.totalDegree_univariateLift_le
      (Lagrange.basis (R i) id x) (0 : Fin 2)).trans
      (lagrangeBasis_degree_le (R i) id x hx)
    have hm := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (if (x, c i) ∈ E then (1 : ℝ) else 0))
      ((Lagrange.basis (R i) id x).eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)))
    rw [MvPolynomial.totalDegree_C, zero_add] at hm
    exact hm.trans (hin.trans (Nat.sub_le_sub_right (hR i) 1))

end Hilbert16
