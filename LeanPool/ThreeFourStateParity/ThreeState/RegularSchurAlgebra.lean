/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularTwoState

public import Mathlib.Data.Matrix.Block

/-! # Exact finite Schur algebra behind the C.2 regular endpoint -/

@[expose] public section

noncomputable section
open Matrix Finset
open scoped BigOperators Matrix.Norms.Operator

namespace C153.RegularTwoState

/-- The actual two-state Schur complement of lamI-L for one eliminated phase. -/
def schur (D : ℂ) (E : Mat) (u v : Vec) (lam : ℂ) : Mat :=
  lam • (1 : Mat) - E - (D + lam)⁻¹ • vecMulVec u v

/-- The Schur center with the fast-return rank-one correction. -/
def correctedCenter (D : ℂ) (E : Mat) (u v : Vec) : Mat :=
  E + D⁻¹ • vecMulVec u v

/-- The first-order Schur resolvent metric, including the squared fast denominator. -/
def correctedMetric (D : ℂ) (u v : Vec) : Mat :=
  1 + (D ^ 2)⁻¹ • vecMulVec u v

/-- The exact identity (C4), with its finite quadratic remainder;
no asymptotic, commutation, or simple-root assumption is involved. -/
theorem schur_expansion_C4 (D : ℂ) (E : Mat) (u v : Vec) (lam : ℂ)
    (hD : D ≠ 0) (hlam : D + lam ≠ 0) :
    schur D E u v lam =
      lam • correctedMetric D u v - correctedCenter D E u v -
        (lam^2 / (D^2 * (D+lam))) • vecMulVec u v := by
  ext i j
  simp only [schur, correctedMetric, correctedCenter, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The finite one-phase elimination keeps the actual source vector. -/
theorem block_resolvent_slow_entrance (D : ℂ) (E : Mat) (u v : Vec) (lam x π₁ : ℂ)
    (y πS : Vec) (hlam : D + lam ≠ 0)
    (hf : (D + lam) * x - v ⬝ᵥ y = π₁)
    (hs : (lam • (1 : Mat) - E) *ᵥ y - x • u = πS) :
    (schur D E u v lam) *ᵥ y = πS + (π₁ / (D + lam)) • u := by
  have hx : x = (π₁ + v ⬝ᵥ y) / (D + lam) := by
    apply (eq_div_iff hlam).2
    linear_combination hf
  ext i
  have hi := congrFun hs i
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
  simp only [schur, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_mulVec, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Matrix.one_mulVec]
  rw [hx] at hi
  simp only [div_eq_mul_inv] at hi ⊢
  linear_combination hi

/-- The fast entrance contributes the scalar term π₁/(D+lam), and the
observation on the slow resolvent is 1ᵀ+v/(D+lam), not 1ᵀ in general. -/
theorem block_resolvent_observation (D lam x π₁ : ℂ) (v y : Vec) (hlam : D + lam ≠ 0)
    (hf : (D + lam) * x - v ⬝ᵥ y = π₁) :
    x + (∑ j : Fin 2, y j) =
      π₁ / (D + lam) + (fun j => 1 + v j / (D + lam)) ⬝ᵥ y := by
  have hx : x = (π₁ + v ⬝ᵥ y) / (D + lam) := by
    apply (eq_div_iff hlam).2
    linear_combination hf
  rw [hx]
  simp only [dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
  ring

/-- The literal 1+2 block generator in the paper's column convention. -/
def blockGenerator (D : ℂ) (E : Mat) (u v : Vec) :
    Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (fun _ _ => -D) (fun _ j => v j) (fun i _ => u i) E

/-- The full shifted generator blocks used in the resolvent identity. -/
def shiftedBlocks (D : ℂ) (E : Mat) (u v : Vec) (lam : ℂ) :
    Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (fun _ _ => D + lam) (fun _ j => -v j) (fun i _ => -u i) (lam • (1 : Mat) - E)

/-- Assemble the scalar fast coordinate and two-component slow vector. -/
def blockVector (x : ℂ) (y : Vec) : Unit ⊕ Fin 2 → ℂ :=
  Sum.elim (fun _ => x) y

theorem shiftedBlocks_eq (D : ℂ) (E : Mat) (u v : Vec) (lam : ℂ) :
    shiftedBlocks D E u v lam =
      lam • (1 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℂ) - blockGenerator D E u v := by
  ext i j
  cases i <;> cases j <;>
    simp [shiftedBlocks, blockGenerator, Matrix.one_apply, Matrix.fromBlocks, add_comm]

/-- The scalar and two-state row equations are derived from the literal
block matrix solve, not assumed of independently chosen c or w. -/
theorem block_matrix_equations (D : ℂ) (E : Mat) (u v : Vec) (lam x π₁ : ℂ)
    (y πS : Vec)
    (h : (lam • (1 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℂ) - blockGenerator D E u v) *ᵥ
      blockVector x y = blockVector π₁ πS) :
    (D + lam) * x - v ⬝ᵥ y = π₁ ∧ (lam • (1 : Mat) - E) *ᵥ y - x • u = πS := by
  rw [← shiftedBlocks_eq] at h
  constructor
  · have h₁ := congrFun h (Sum.inl ())
    simp [shiftedBlocks, Matrix.fromBlocks, blockVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h₁ ⊢
    linear_combination h₁
  · ext i
    have hi := congrFun h (Sum.inr i)
    simp [shiftedBlocks, Matrix.fromBlocks, blockVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at hi ⊢
    linear_combination hi

/-- The exact finite observed resolvent readback. Schur invertibility is
explicit, rather than a hidden diagonalizability assumption. -/
theorem observed_block_resolvent_readback (D : ℂ) (E : Mat) (u v : Vec) (lam x π₁ : ℂ)
    (y πS : Vec) (hlam : D + lam ≠ 0) (hS : IsUnit (schur D E u v lam).det)
    (h : (lam • (1 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℂ) - blockGenerator D E u v) *ᵥ
      blockVector x y = blockVector π₁ πS) :
    x + (∑ j : Fin 2, y j) =
      π₁ / (D + lam) + (fun j => 1 + v j / (D + lam)) ⬝ᵥ
        ((schur D E u v lam)⁻¹ *ᵥ (πS + (π₁ / (D + lam)) • u)) := by
  obtain ⟨hf, hs⟩ := block_matrix_equations D E u v lam x π₁ y πS h
  have he := block_resolvent_slow_entrance D E u v lam x π₁ y πS hlam hf hs
  have hy := congrArg (fun z : Vec => (schur D E u v lam)⁻¹ *ᵥ z) he
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS, Matrix.one_mulVec] at hy
  rw [block_resolvent_observation D lam x π₁ v y hlam hf, ← hy]

/-- The limiting linear Schur pencil factors into T(lamI-G).
This is the algebraic source of the T⁻¹ on the effective entrance. -/
theorem limiting_pencil_factors (T C : Mat) (lam : ℂ) (hT : IsUnit T.det) :
    lam • T - C = T * (lam • (1 : Mat) - T⁻¹ * C) := by
  rw [mul_sub, Algebra.mul_smul_comm, mul_one, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hT, one_mul]

/-- A uniform entrywise estimate for the exact remainder in (C4) on any
bounded contour on which |D|≥2R and the normalized block factors are
bounded. No spectral-contour convergence is asserted. -/
theorem schur_remainder_entry_bound (D lam u v : ℂ) (R U V : ℝ)
    (hD : D ≠ 0) (hLarge : 2 * R ≤ ‖D‖) (hlam : ‖lam‖ ≤ R)
    (hu : ‖u / D‖ ≤ U) (hv : ‖v / D‖ ≤ V) :
    ‖(lam^2 / (D^2 * (D + lam))) * (u * v)‖ ≤ 2 * (R^2 * U * V) / ‖D‖ := by
  have hr : 0 ≤ R := (norm_nonneg lam).trans hlam
  have hu₀ : 0 ≤ U := (norm_nonneg (u/D)).trans hu
  have hv₀ : 0 ≤ V := (norm_nonneg (v/D)).trans hv
  have hd : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have htri := norm_sub_le (D+lam) lam
  rw [add_sub_cancel_right] at htri
  have hden : ‖D‖ / 2 ≤ ‖D+lam‖ := by linarith
  have hlamD : D+lam ≠ 0 := norm_pos_iff.mp ((half_pos hd).trans_le hden)
  have he : (lam^2 / (D^2 * (D + lam))) * (u*v) = lam^2 * (u/D) * (v/D) / (D+lam) := by
    field_simp
  rw [he, norm_div, norm_mul, norm_mul, norm_pow]
  have hnum : ‖lam‖ ^ 2 * ‖u/D‖ * ‖v/D‖ ≤ R^2 * U * V :=
    mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg lam) hlam 2)
      hu (norm_nonneg _) (by positivity))
      hv (norm_nonneg _) (by positivity)
  calc
    _ ≤ (R^2 * U * V) / ‖D+lam‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ (R^2 * U * V) / (‖D‖ / 2) := div_le_div_of_nonneg_left (by positivity) (half_pos hd) hden
    _ = _ := by field_simp

end C153.RegularTwoState
