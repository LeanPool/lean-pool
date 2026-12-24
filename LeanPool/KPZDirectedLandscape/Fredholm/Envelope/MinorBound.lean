/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
public import Mathlib.Analysis.Real.Sqrt
import LeanPool.KPZDirectedLandscape.Fredholm.Hadamard.Bound

/-!
# Pointwise Fredholm minor bound

A separated bound on kernel entries yields the Hadamard bound used at ls:705.
Only the products of the two weights at each sampled point enter the estimate.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

private theorem envelope_sqrt_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt x ^ n = Real.sqrt (x ^ n) := by
  induction n with
  | zero => simp only [pow_zero, Real.sqrt_one]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, Real.sqrt_mul (pow_nonneg hx n)]

private theorem envelope_norm_det_le_of_entries_le_one
    {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (A : Matrix (Fin k) (Fin k) 𝕜)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ Real.sqrt ((k : ℝ) ^ k) := by
  calc
    ‖A.det‖ ≤ ∏ i, Real.sqrt (∑ j, ‖A i j‖ ^ 2) := norm_det_le_prod_row_norm A
    _ ≤ ∏ _i : Fin k, Real.sqrt (k : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) ?_
      intro i _
      apply Real.sqrt_le_sqrt
      calc
        (∑ j, ‖A i j‖ ^ 2) ≤ ∑ _j : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2).trans_eq
            (one_pow 2)
        _ = (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
          Fintype.card_fin]
    _ = Real.sqrt ((k : ℝ) ^ k) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        envelope_sqrt_pow (k : ℝ) (Nat.cast_nonneg k)]

/-- Bound a sampled minor by the product of the paired weights at its sample points. -/
theorem norm_minor_le_hadamard_envelope {X 𝕜 : Type*} [RCLike 𝕜]
    {K : X → X → 𝕜} {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hbound : ∀ x y, ‖K x y‖ ≤ a x * b y) {k : ℕ} (z : Fin k → X) :
    ‖minor K z‖ ≤ Real.sqrt ((k : ℝ) ^ k) * (∏ i, a (z i) * b (z i)) := by
  have hprod : 0 ≤ ∏ i, a (z i) * b (z i) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (ha (z i)) (hb (z i))
  by_cases hazero : ∃ i, a (z i) = 0
  · obtain ⟨i, hi⟩ := hazero
    have hzero : minor K z = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      change K (z i) (z j) = 0
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa only [hi, zero_mul] using hbound (z i) (z j)) (norm_nonneg _)
    rw [hzero, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hprod
  by_cases hbzero : ∃ j, b (z j) = 0
  · obtain ⟨j, hj⟩ := hbzero
    have hzero : minor K z = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      change K (z i) (z j) = 0
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa only [hj, mul_zero] using hbound (z i) (z j)) (norm_nonneg _)
    rw [hzero, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hprod
  let left : Fin k → 𝕜 := fun i => (a (z i) : 𝕜)
  let right : Fin k → 𝕜 := fun j => (b (z j) : 𝕜)
  have hleft (i : Fin k) : ‖left i‖ = a (z i) :=
    (RCLike.norm_ofReal _).trans (abs_of_nonneg (ha (z i)))
  have hright (j : Fin k) : ‖right j‖ = b (z j) :=
    (RCLike.norm_ofReal _).trans (abs_of_nonneg (hb (z j)))
  have hpos (i j : Fin k) : 0 < a (z i) * b (z j) :=
    mul_pos (lt_of_le_of_ne (ha (z i)) (fun h => hazero ⟨i, h.symm⟩))
      (lt_of_le_of_ne (hb (z j)) (fun h => hbzero ⟨j, h.symm⟩))
  let A : Matrix (Fin k) (Fin k) 𝕜 :=
    Matrix.of fun i j => K (z i) (z j) / (left i * right j)
  have hA (i j : Fin k) : ‖A i j‖ ≤ 1 := by
    change ‖K (z i) (z j) / (left i * right j)‖ ≤ 1
    rw [norm_div, norm_mul, hleft, hright]
    exact (div_le_one (hpos i j)).2 (hbound (z i) (z j))
  let B : Matrix (Fin k) (Fin k) 𝕜 := Matrix.of fun i j => right j * A i j
  have hmatrix : (Matrix.of fun i j => K (z i) (z j)) =
      (Matrix.of fun i j => left i * B i j) := by
    ext i j
    change K (z i) (z j) = left i * (right j * (K (z i) (z j) / (left i * right j)))
    have hne : left i * right j ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_mul, hleft, hright]
      exact (hpos i j).ne'
    rw [← mul_assoc, mul_comm, div_mul_cancel₀ _ hne]
  have hdet : minor K z = (∏ i, left i) * ((∏ j, right j) * A.det) := by
    unfold minor
    rw [hmatrix, Matrix.det_mul_column]
    change (∏ i, left i) * (Matrix.of fun i j => right j * A i j).det = _
    rw [Matrix.det_mul_row]
  calc
    ‖minor K z‖ = ‖A.det‖ * (∏ i, a (z i) * b (z i)) := by
      rw [hdet]
      simp only [norm_mul, norm_prod, hleft, hright, Finset.prod_mul_distrib]
      exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)
    _ ≤ Real.sqrt ((k : ℝ) ^ k) * (∏ i, a (z i) * b (z i)) :=
      mul_le_mul_of_nonneg_right (envelope_norm_det_le_of_entries_le_one A hA) hprod

end KPZDirectedLandscape.Fredholm
