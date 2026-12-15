/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.PositiveInterpolation

/-! Degree estimates for the explicit interpolation formulas of source §2.2, lines 199–203.
These estimates do not require positive values or distinct row heights. -/

@[expose] public section

noncomputable section
namespace Hilbert16

/-- Each Lagrange basis is a product of at most `card - 1` linear factors.
Source: the elementary degree calculation in §2.2, lines 199–203. -/
theorem lagrangeBasis_degree_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℝ)
    (i : ι) (hi : i ∈ S) : (Lagrange.basis S v i).natDegree ≤ S.card - 1 := by
  classical
  unfold Lagrange.basis
  calc
    _ ≤ ∑ j ∈ S.erase i, (Lagrange.basisDivisor (v i) (v j)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ S.erase i, 1 := by
      apply Finset.sum_le_sum
      intro j hj
      unfold Lagrange.basisDivisor
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    _ = S.card - 1 := by simp [Finset.card_erase_of_mem hi]

/-- The squared tensor interpolant has degree at most `8s-2`, for arbitrary real data.
Source: §2.2, lines 199–203. Bound each inner square by `4s-2`, the outer square by
`4s`, then add the bounds under products and preserve them under finite sums. -/
theorem positiveInterpolant_degree_le {s : ℕ} (hs : 2 ≤ s)
    (c : Fin (2 * s + 1) → ℝ) (R : Fin (2 * s + 1) → Finset ℝ)
    (hR : ∀ j, (R j).card ≤ 2 * s) (d : Fin (2 * s + 1) → ℝ → ℝ) :
    (positiveInterpolant c R d).totalDegree ≤ 8 * s - 2 := by
  classical
  have hrow (j : Fin (2 * s + 1)) :
      ((positiveInterpolationRow (R j) (d j)).eval₂ MvPolynomial.C
        (MvPolynomial.X (0 : Fin 2))).totalDegree ≤ 4 * s - 2 := by
    by_cases hne : (R j).Nonempty
    · simp only [positiveInterpolationRow, ite_eq_left hne, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro r hr
      have hb := (MvPolynomial.totalDegree_univariateLift_le
        (Lagrange.basis (R j) id r) (0 : Fin 2)).trans
        (lagrangeBasis_degree_le (R j) id r hr)
      have hp := MvPolynomial.totalDegree_pow
        ((Lagrange.basis (R j) id r).eval₂ MvPolynomial.C
          (MvPolynomial.X (0 : Fin 2))) 2
      have hm := MvPolynomial.totalDegree_mul (MvPolynomial.C (d j r))
        (((Lagrange.basis (R j) id r).eval₂ MvPolynomial.C
          (MvPolynomial.X (0 : Fin 2))) ^ 2)
      rw [MvPolynomial.totalDegree_C] at hm
      have hc := hR j
      omega
    · simp [positiveInterpolationRow, hne]
  unfold positiveInterpolant
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have hb := (MvPolynomial.totalDegree_univariateLift_le
    (Lagrange.basis Finset.univ c j) (1 : Fin 2)).trans
    (lagrangeBasis_degree_le Finset.univ c j (Finset.mem_univ j))
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hb
  have hp := MvPolynomial.totalDegree_pow
    ((Lagrange.basis Finset.univ c j).eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2))) 2
  have hm := MvPolynomial.totalDegree_mul
    (((Lagrange.basis Finset.univ c j).eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2))) ^ 2)
    ((positiveInterpolationRow (R j) (d j)).eval₂ MvPolynomial.C
      (MvPolynomial.X (0 : Fin 2)))
  have hr := hrow j
  omega

end Hilbert16
