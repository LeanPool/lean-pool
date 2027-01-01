/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.Density
public import LeanPool.ErdosNesetril.Certificate.Gram
public import Mathlib.Tactic.Linarith

/-! The final linear combination in the proof of Proposition 3.6, expressed
for arbitrary finite index sets of degree rows and weighted squares. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- A rational square gives a nonnegative contribution when contracted
with a real positive semidefinite matrix. -/
theorem weighted_square_nonneg {I : Type*} [Fintype I] (M : Matrix I I ℝ)
    (hM : M.PosSemidef) (q : ℚ) (hq : 0 ≤ q) (v : I → ℤ) :
    0 ≤ (q : ℝ) * ∑ i, ∑ j, (v i : ℝ) * M i j * (v j : ℝ) := by
  apply mul_nonneg (by exact_mod_cast hq)
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (fun i => (v i : ℝ))
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h

/-- The certificate's algebraic conclusion for any nonnegative pattern
density vector satisfying its degree rows and weighted squares. -/
theorem linear_bound {I J : Type*} [Fintype I] [Fintype J]
    (t : Pattern → ℝ) (o residual : Pattern → ℝ)
    (E : I → Pattern → ℝ) (y : I → ℝ) (Q : J → Pattern → ℝ)
    (hnonneg : ∀ K, 0 ≤ t K)
    (hdegree : ∀ i, ∑ K, E i K * t K = 0)
    (hpositive : ∀ j, 0 ≤ ∑ K, Q j K * t K)
    (hidentity : ∀ K, o K = (∑ i, y i * E i K) - (∑ j, Q j K) + residual K)
    (hzero : ∀ K ∈ P5, residual K = 0)
    (hslack : ∀ K ∉ P5, residual K ≤ -(c₀ : ℝ)) :
    (∑ K, o K * t K) ≤ -(c₀ : ℝ) * ∑ K : Pattern with K ∉ P5, t K := by
  simp_rw [hidentity, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul]
  have he : (∑ K, ∑ i, y i * E i K * t K) = 0 := by
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hdegree, mul_zero, Finset.sum_const_zero]
  have hq : 0 ≤ ∑ K, ∑ j, Q j K * t K := by
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun j _ => hpositive j
  rw [he]
  have hr : (∑ K, residual K * t K) ≤ -(c₀ : ℝ) * ∑ K : Pattern with K ∉ P5, t K := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun K _ => ?_
    by_cases hk : K ∈ P5
    · simp [hk, hzero K hk]
    · simpa [hk] using mul_le_mul_of_nonneg_right (hslack K hk) (hnonneg K)
  linarith

/-- Undo the normalization of the objective once the certificate gives the
bound on its linear form. -/
theorem loss_le_of_objective {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) (w : Edge H → ℝ) (o : Pattern → ℝ)
    (hD : 0 < D) (hw : w ≠ 0)
    (hobjective : (∑ e, w e * loss H D w e) / ((D : ℝ) ^ 2 * W₂ H w) - 5 / 2 =
      ∑ K, o K * tK K H w D)
    (hbound : (∑ K, o K * tK K H w D) ≤
      -(c₀ : ℝ) * ∑ K : Pattern with K ∉ P5, tK K H w D) :
    (∑ e, w e * loss H D w e) ≤
      ((5 / 2 : ℝ) - (c₀ : ℝ) * ∑ K : Pattern with K ∉ P5, tK K H w D) *
        (D : ℝ) ^ 2 * W₂ H w := by
  rw [← hobjective] at hbound
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hden : 0 < (D : ℝ) ^ 2 * W₂ H w := mul_pos (pow_pos hD' _) (W₂_pos hw)
  rw [mul_assoc, ← div_le_iff₀ hden]
  linarith

end EN.Certificate
