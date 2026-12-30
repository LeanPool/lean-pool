/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Heavy/light block Loewner splitting and unified prefix square-root tail bound

This file formalizes two core analytic/matrix lemmas for the spectral-band assembly:

1. **Heavy/light block Loewner splitting:** For a complex Hermitian
   positive semidefinite matrix `Q : Matrix (Fin n) (Fin n) ℂ`, a subset `H : Finset (Fin n)`
   (with complement `Hᶜ`), and `ε ∈ (0, 1]`, splitting `Q` into
   `Q₁ := heavyLightQ1 H ε Q` and `Q₂ := heavyLightQ2 H ε Q` gives `Q₁ ≽ 0`, `Q₂ ≽ 0`,
   `Q₁ + Q₂ - Q ≽ 0`, the off-diagonal Frobenius bound
   `∑ i ∈ H, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2 ≤ opNormQ * ∑ j ∈ Hᶜ, (Q j j).re`, and the exact Frobenius
   norm decomposition of `Q₂`.

2. **Unified prefix `∑ √(q_i)` tail bound:** For any nonnegative sequence
   (or `Fin n → ℝ` supported on `H_tot`) satisfying the prefix upper bound
   `q_m ≤ (C_k / m) * exp (P / m)`, bounds `∑ √(q_i)` via Cauchy–Schwarz on the prefix
   `m ≤ ⌊P / u_cut⌋` and an explicit piecewise smooth antiderivative majorant (split at `P / 6`,
   corresponding to `v = P / (2x) = 3`) on the tail.
-/

open scoped ComplexOrder

public section

namespace Lieb

/-! ### Heavy/light block Loewner splitting -/

/-- Principal block restriction of a matrix `Q` to `H × H`, zeroing all other entries. -/
@[expose] def blockRestrict {n : ℕ} (H : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i ∈ H ∧ j ∈ H then Q i j else 0

/-- Heavy-block part `Q₁ = (1 - ε) • Q_HH ⊕ 0_L` of the heavy/light Loewner split. -/
@[expose] def heavyLightQ1 {n : ℕ} (H : Finset (Fin n)) (ε : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((1 - ε : ℝ) : ℂ) • blockRestrict H Q

/-- Reweighted remainder `Q₂ = [[ε Q_HH, Q_HL], [Q_LH, ε⁻¹ Q_LL]]` of the heavy/light Loewner
split. -/
@[expose] noncomputable def heavyLightQ2 {n : ℕ} (H : Finset (Fin n)) (ε : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i ∈ H then
      if j ∈ H then (ε : ℂ) * Q i j else Q i j
    else
      if j ∈ H then Q i j else (ε⁻¹ : ℂ) * Q i j

@[simp]
theorem blockRestrict_apply {n : ℕ} (H : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    blockRestrict H Q i j = if i ∈ H ∧ j ∈ H then Q i j else 0 := rfl

@[simp]
theorem heavyLightQ1_apply {n : ℕ} (H : Finset (Fin n)) (ε : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    heavyLightQ1 H ε Q i j = if i ∈ H ∧ j ∈ H then ((1 - ε : ℝ) : ℂ) * Q i j else 0 := by
  simp only [heavyLightQ1, Matrix.smul_apply, smul_eq_mul, blockRestrict_apply]
  split_ifs <;> simp

@[simp]
theorem heavyLightQ2_apply {n : ℕ} (H : Finset (Fin n)) (ε : ℝ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    heavyLightQ2 H ε Q i j =
      if i ∈ H then
        if j ∈ H then (ε : ℂ) * Q i j else Q i j
      else
        if j ∈ H then Q i j else (ε⁻¹ : ℂ) * Q i j := rfl

/-- Principal block restriction preserves positive semidefiniteness. -/
theorem posSemidef_blockRestrict {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    (H : Finset (Fin n)) : (blockRestrict H Q).PosSemidef := by
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => if i ∈ H then (1 : ℂ) else 0
  have hEq : blockRestrict H Q = D.conjTranspose * Q * D := by
    ext i j
    simp only [blockRestrict_apply, D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Pi.star_apply]
    by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;> simp [hi, hj]
  rw [hEq]
  exact hQ.conjTranspose_mul_mul_same D

/-- The heavy-block component `Q₁` is positive semidefinite for `ε ≤ 1`. -/
theorem posSemidef_heavyLightQ1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    (H : Finset (Fin n)) {ε : ℝ} (hε1 : ε ≤ 1) : (heavyLightQ1 H ε Q).PosSemidef := by
  have hnonneg : (0 : ℂ) ≤ ((1 - ε : ℝ) : ℂ) := by
    rw [Complex.nonneg_iff]
    exact ⟨by simp; linarith, by simp⟩
  exact (posSemidef_blockRestrict hQ H).smul hnonneg

/-- The reweighted remainder `Q₂` is positive semidefinite for `0 < ε`. -/
theorem posSemidef_heavyLightQ2 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    (H : Finset (Fin n)) {ε : ℝ} (hε0 : 0 < ε) : (heavyLightQ2 H ε Q).PosSemidef := by
  let d : Fin n → ℂ := fun i =>
    if i ∈ H then (Real.sqrt ε : ℂ) else ((Real.sqrt ε)⁻¹ : ℂ)
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
  have hsqrt_mul : (Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ) = (ε : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hε0.le
  have hsqrt_inv_mul : ((Real.sqrt ε)⁻¹ : ℂ) * ((Real.sqrt ε)⁻¹ : ℂ) = (ε⁻¹ : ℂ) := by
    have h1 : (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ = ε⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hε0.le]
    exact_mod_cast h1
  have hsqrt_cancel : (Real.sqrt ε : ℂ) * ((Real.sqrt ε)⁻¹ : ℂ) = 1 := by
    have h1 : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 := mul_inv_cancel₀ hsqrt_ne
    exact_mod_cast h1
  have hEq : heavyLightQ2 H ε Q = D.conjTranspose * Q * D := by
    ext i j
    simp only [heavyLightQ2_apply, D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Pi.star_apply, d]
    by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;>
      simp only [hi, hj, ↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    · calc
        (ε : ℂ) * Q i j = ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)) * Q i j := by rw [hsqrt_mul]
        _ = (Real.sqrt ε : ℂ) * Q i j * (Real.sqrt ε : ℂ) := by ring
    · calc
        Q i j = ((Real.sqrt ε : ℂ) * ((Real.sqrt ε)⁻¹ : ℂ)) * Q i j := by rw [hsqrt_cancel, one_mul]
        _ = (Real.sqrt ε : ℂ) * Q i j * ((Real.sqrt ε)⁻¹ : ℂ) := by ring
    · calc
        Q i j = ((Real.sqrt ε : ℂ) * ((Real.sqrt ε)⁻¹ : ℂ)) * Q i j := by rw [hsqrt_cancel, one_mul]
        _ = ((Real.sqrt ε)⁻¹ : ℂ) * Q i j * (Real.sqrt ε : ℂ) := by ring
    · calc
        (ε⁻¹ : ℂ) * Q i j = (((Real.sqrt ε)⁻¹ : ℂ) * ((Real.sqrt ε)⁻¹ : ℂ)) * Q i j := by
          rw [hsqrt_inv_mul]
        _ = ((Real.sqrt ε)⁻¹ : ℂ) * Q i j * ((Real.sqrt ε)⁻¹ : ℂ) := by ring
  rw [hEq]
  exact hQ.conjTranspose_mul_mul_same D

/-- Exact identity `Q₁ + Q₂ - Q = (ε⁻¹ - 1) • Q_LL`. -/
theorem heavyLightQ1_add_heavyLightQ2_sub_eq {n : ℕ} (H : Finset (Fin n)) (ε : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    heavyLightQ1 H ε Q + heavyLightQ2 H ε Q - Q =
      ((ε⁻¹ - 1 : ℝ) : ℂ) • blockRestrict Hᶜ Q := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    heavyLightQ1_apply, heavyLightQ2_apply, blockRestrict_apply, Finset.mem_compl]
  by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;> simp [hi, hj] <;> ring

/-- Loewner dominance `Q ≼ Q₁ + Q₂`, i.e., `(Q₁ + Q₂ - Q).PosSemidef`, for `0 < ε ≤ 1`. -/
theorem posSemidef_heavyLightQ1_add_heavyLightQ2_sub {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (H : Finset (Fin n)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (heavyLightQ1 H ε Q + heavyLightQ2 H ε Q - Q).PosSemidef := by
  rw [heavyLightQ1_add_heavyLightQ2_sub_eq]
  have h1 : (1 : ℝ) ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
  have hnonneg : (0 : ℂ) ≤ ((ε⁻¹ - 1 : ℝ) : ℂ) := by
    rw [Complex.nonneg_iff]
    exact ⟨by simp; linarith, by simp⟩
  exact (posSemidef_blockRestrict hQ Hᶜ).smul hnonneg

/-- If `0 ≼ Q ≼ opNormQ • 1`, then `Q * Q ≼ opNormQ • Q`,
i.e., `(opNormQ • Q - Q * Q).PosSemidef`. -/
theorem posSemidef_smul_sub_mul_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    {opNormQ : ℝ} (hQle : ((opNormQ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q).PosSemidef) :
    ((opNormQ : ℂ) • Q - Q * Q).PosSemidef := by
  let hH := hQ.isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  let ev : Fin n → ℝ := hH.eigenvalues
  have hU_mul_star : U * U.conjTranspose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hstar_mul_U : U.conjTranspose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : Q = U * Matrix.diagonal (fun k => (ev k : ℂ)) * U.conjTranspose := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hconj_le :
      (Matrix.diagonal fun k => ((opNormQ - ev k : ℝ) : ℂ)).PosSemidef := by
    have h1 :
        (U.conjTranspose * ((opNormQ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q) * U).PosSemidef :=
      hQle.conjTranspose_mul_mul_same U
    have hEq :
        U.conjTranspose * ((opNormQ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q) * U =
          Matrix.diagonal fun k => ((opNormQ - ev k : ℝ) : ℂ) := by
      calc
        U.conjTranspose * ((opNormQ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q) * U
            = (opNormQ : ℂ) • (U.conjTranspose * U) -
                (U.conjTranspose * U) * Matrix.diagonal (fun k => (ev k : ℂ)) *
                  (U.conjTranspose * U) := by
                conv_lhs => rw [hspec]
                simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = (opNormQ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
              Matrix.diagonal (fun k => (ev k : ℂ)) := by
                rw [hstar_mul_U, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.diagonal fun k => ((opNormQ - ev k : ℝ) : ℂ) := by
                ext i j
                by_cases hij : i = j <;> simp [hij]
    rwa [hEq] at h1
  have hev_le : ∀ k, ev k ≤ opNormQ := by
    intro k
    have hk := hconj_le.diag_nonneg (i := k)
    simp only [Matrix.diagonal_apply_eq, Complex.nonneg_iff, Complex.ofReal_re] at hk
    linarith
  have hdiag_psd :
      (Matrix.diagonal fun k => ((opNormQ * ev k - ev k * ev k : ℝ) : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    rw [Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    have h0 : 0 ≤ ev k := hQ.eigenvalues_nonneg k
    have h1 : 0 ≤ opNormQ - ev k := sub_nonneg.mpr (hev_le k)
    have hmul : 0 ≤ ev k * (opNormQ - ev k) := mul_nonneg h0 h1
    simp only [Complex.ofReal_re]
    linarith
  have hEq2 :
      (opNormQ : ℂ) • Q - Q * Q =
        (U.conjTranspose).conjTranspose *
          (Matrix.diagonal fun k => ((opNormQ * ev k - ev k * ev k : ℝ) : ℂ)) *
          U.conjTranspose := by
    have hQ2 :
        Q * Q = U * Matrix.diagonal (fun k => ((ev k * ev k : ℝ) : ℂ)) * U.conjTranspose := by
      calc
        Q * Q = (U * Matrix.diagonal (fun k => (ev k : ℂ)) * U.conjTranspose) *
            (U * Matrix.diagonal (fun k => (ev k : ℂ)) * U.conjTranspose) := by
              conv_lhs => rw [hspec]
        _ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * (U.conjTranspose * U) *
            Matrix.diagonal (fun k => (ev k : ℂ)) * U.conjTranspose := by
              simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => (ev k : ℂ)) *
            Matrix.diagonal (fun k => (ev k : ℂ))) * U.conjTranspose := by
              rw [hstar_mul_U, Matrix.mul_one]
              simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => ((ev k * ev k : ℝ) : ℂ)) * U.conjTranspose := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2
              ext k
              simp
    have hdiag_sub :
        Matrix.diagonal (fun k => ((opNormQ * ev k - ev k * ev k : ℝ) : ℂ)) =
          (opNormQ : ℂ) • Matrix.diagonal (fun k => (ev k : ℂ)) -
            Matrix.diagonal (fun k => ((ev k * ev k : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [Matrix.conjTranspose_conjTranspose, hdiag_sub]
    calc
      (opNormQ : ℂ) • Q - Q * Q
          = (opNormQ : ℂ) • (U * Matrix.diagonal (fun k => (ev k : ℂ)) * U.conjTranspose) -
              U * Matrix.diagonal (fun k => ((ev k * ev k : ℝ) : ℂ)) * U.conjTranspose := by
              rw [hQ2]
              conv_lhs => rw [hspec]
      _ = U * ((opNormQ : ℂ) • Matrix.diagonal (fun k => (ev k : ℂ)) -
              Matrix.diagonal (fun k => ((ev k * ev k : ℝ) : ℂ))) * U.conjTranspose := by
              simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hEq2]
  exact hdiag_psd.conjTranspose_mul_mul_same U.conjTranspose

/-- Column squared-norm bound `∑ i, ‖Q i j‖ ^ 2 ≤ opNormQ * (Q j j).re` for
`0 ≼ Q ≼ opNormQ • 1`. -/
theorem sum_norm_sq_col_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    {opNormQ : ℝ} (hQle : ((opNormQ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q).PosSemidef)
    (j : Fin n) :
    ∑ i : Fin n, ‖Q i j‖ ^ 2 ≤ opNormQ * (Q j j).re := by
  have hpsd := posSemidef_smul_sub_mul_self hQ hQle
  have hdiag := hpsd.diag_nonneg (i := j)
  rw [Complex.nonneg_iff] at hdiag
  have hre : 0 ≤ (((opNormQ : ℂ) • Q - Q * Q) j j).re := hdiag.1
  have hQ2_re : ((Q * Q) j j).re = ∑ i : Fin n, ‖Q i j‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hji : Q j i = star (Q i j) := by
      have h := congr_fun (congr_fun hQ.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hji, Complex.star_def, Complex.conj_mul']
    norm_cast
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hQ2_re] at hre
  linarith

/-- Off-diagonal Frobenius bound `‖Q_HL‖_F^2 ≤ opNormQ * tr(Q_LL)` for
`0 ≼ Q ≼ opNormQ • 1`. -/
theorem frob_offDiag_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    {opNormQ : ℝ} (hQle : ((opNormQ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q).PosSemidef)
    (H : Finset (Fin n)) :
    ∑ i ∈ H, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2 ≤ opNormQ * ∑ j ∈ Hᶜ, (Q j j).re := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    ∑ i ∈ H, ‖Q i j‖ ^ 2 ≤ ∑ i : Fin n, ‖Q i j‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
    _ ≤ opNormQ * (Q j j).re := sum_norm_sq_col_le hQ hQle j

/-- Exact Frobenius norm decomposition of `Q₂`. -/
theorem frob_sq_heavyLightQ2 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian)
    (H : Finset (Fin n)) (ε : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, ‖heavyLightQ2 H ε Q i j‖ ^ 2 =
      ε ^ 2 * (∑ i ∈ H, ∑ j ∈ H, ‖Q i j‖ ^ 2) +
        2 * (∑ i ∈ H, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2) +
        ε⁻¹ ^ 2 * (∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2) := by
  have hsplit : ∀ f : Fin n → Fin n → ℝ,
      ∑ i : Fin n, ∑ j : Fin n, f i j =
        (∑ i ∈ H, ∑ j ∈ H, f i j) + (∑ i ∈ H, ∑ j ∈ Hᶜ, f i j) +
          (∑ i ∈ Hᶜ, ∑ j ∈ H, f i j) + (∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, f i j) := by
    intro f
    rw [← Finset.sum_add_sum_compl H fun i => ∑ j : Fin n, f i j]
    have h1 : ∑ i ∈ H, ∑ j : Fin n, f i j =
        (∑ i ∈ H, ∑ j ∈ H, f i j) + ∑ i ∈ H, ∑ j ∈ Hᶜ, f i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl H (f i)).symm
    have h2 : ∑ i ∈ Hᶜ, ∑ j : Fin n, f i j =
        (∑ i ∈ Hᶜ, ∑ j ∈ H, f i j) + ∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, f i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl H (f i)).symm
    rw [h1, h2]
    ring
  rw [hsplit]
  have hHH :
      ∑ i ∈ H, ∑ j ∈ H, ‖heavyLightQ2 H ε Q i j‖ ^ 2 =
        ε ^ 2 * ∑ i ∈ H, ∑ j ∈ H, ‖Q i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hi, hj, mul_pow]
  have hHL :
      ∑ i ∈ H, ∑ j ∈ Hᶜ, ‖heavyLightQ2 H ε Q i j‖ ^ 2 =
        ∑ i ∈ H, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ∉ H := Finset.mem_compl.mp hj
    simp [hi, hj']
  have hLH :
      ∑ i ∈ Hᶜ, ∑ j ∈ H, ‖heavyLightQ2 H ε Q i j‖ ^ 2 =
        ∑ i ∈ H, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ∉ H := Finset.mem_compl.mp hi
    have hsym : Q i j = star (Q j i) := by
      have h := congr_fun (congr_fun hQ.eq i) j
      simpa [Matrix.conjTranspose_apply] using h.symm
    simp [hi', hj, hsym]
  have hLL :
      ∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, ‖heavyLightQ2 H ε Q i j‖ ^ 2 =
        ε⁻¹ ^ 2 * ∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' : i ∉ H := Finset.mem_compl.mp hi
    have hj' : j ∉ H := Finset.mem_compl.mp hj
    simp [hi', hj', mul_pow]
  rw [hHH, hHL, hLH, hLL]
  ring

/-- Bundled heavy/light block Loewner splitting. -/
theorem heavyLightSplit {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef)
    {opNormQ : ℝ} (hQle : ((opNormQ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Q).PosSemidef)
    (H : Finset (Fin n)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (heavyLightQ1 H ε Q).PosSemidef ∧
      (heavyLightQ2 H ε Q).PosSemidef ∧
      (heavyLightQ1 H ε Q + heavyLightQ2 H ε Q - Q).PosSemidef ∧
      ∑ i ∈ H, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2 ≤ opNormQ * ∑ j ∈ Hᶜ, (Q j j).re ∧
      ∑ i : Fin n, ∑ j : Fin n, ‖heavyLightQ2 H ε Q i j‖ ^ 2 =
        ε ^ 2 * (∑ i ∈ H, ∑ j ∈ H, ‖Q i j‖ ^ 2) +
          2 * (∑ i ∈ H, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2) +
          ε⁻¹ ^ 2 * (∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, ‖Q i j‖ ^ 2) :=
  ⟨posSemidef_heavyLightQ1 hQ H hε1.le,
    posSemidef_heavyLightQ2 hQ H hε0,
    posSemidef_heavyLightQ1_add_heavyLightQ2_sub hQ H hε0 hε1.le,
    frob_offDiag_le hQ hQle H,
    frob_sq_heavyLightQ2 hQ.isHermitian H ε⟩

/-! ### Unified prefix `∑ √(q_i)` tail bound -/

section TailCalculus

private noncomputable def tailIntegrand (P x : ℝ) : ℝ :=
  Real.exp (P / (2 * x)) / Real.sqrt x

private noncomputable def tailPhi1 (P x : ℝ) : ℝ :=
  -(4 / P) * x * Real.sqrt x * Real.exp (P / (2 * x))

private noncomputable def tailPhi2 (x : ℝ) : ℝ :=
  2 * Real.exp 3 * Real.sqrt x

private noncomputable def tailMajorant (P x : ℝ) : ℝ :=
  if x ≤ P / 6 then tailPhi1 P x - tailPhi1 P (P / 6) else tailPhi2 x - tailPhi2 (P / 6)

private lemma tailIntegrand_nonneg (P x : ℝ) : 0 ≤ tailIntegrand P x := by
  unfold tailIntegrand
  positivity

private lemma tailIntegrand_antitoneOn {P : ℝ} (hP : 0 < P) :
    AntitoneOn (tailIntegrand P) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  unfold tailIntegrand
  have hexp : Real.exp (P / (2 * y)) ≤ Real.exp (P / (2 * x)) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hP.le (by linarith) (by linarith)
  have hsqrt : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  calc
    Real.exp (P / (2 * y)) / Real.sqrt y
        ≤ Real.exp (P / (2 * x)) / Real.sqrt y :=
          div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg y)
    _ ≤ Real.exp (P / (2 * x)) / Real.sqrt x :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hsqrt_pos hsqrt

private lemma hasDerivAt_tailPhi1 {P x : ℝ} (hP : 0 < P) (hx : 0 < x) :
    HasDerivAt (tailPhi1 P) (2 * (1 - 3 * x / P) * tailIntegrand P x) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hPne : P ≠ 0 := hP.ne'
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsqrt_ne : Real.sqrt x ≠ 0 := hsqrt_pos.ne'
  have h1 : HasDerivAt (fun t : ℝ => -(4 / P) * t) (-(4 / P)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(4 / P))
  have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hxne
  have h12 :
      HasDerivAt (fun t : ℝ => -(4 / P) * t * Real.sqrt t)
        (-(4 / P) * Real.sqrt x + -(4 / P) * x * (1 / (2 * Real.sqrt x))) x :=
    h1.mul h2
  have hinv : HasDerivAt (fun t : ℝ => (2 * t)⁻¹) (-2 / (2 * x) ^ 2) x := by
    have hmul : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact HasDerivAt.inv hmul (by positivity)
  have harg : HasDerivAt (fun t : ℝ => P / (2 * t)) (P * (-2 / (2 * x) ^ 2)) x := by
    simpa [div_eq_mul_inv] using hinv.const_mul P
  have hexp :
      HasDerivAt (fun t : ℝ => Real.exp (P / (2 * t)))
        (Real.exp (P / (2 * x)) * (P * (-2 / (2 * x) ^ 2))) x :=
    HasDerivAt.exp harg
  have hprod :
      HasDerivAt (tailPhi1 P)
        ((-(4 / P) * Real.sqrt x + -(4 / P) * x * (1 / (2 * Real.sqrt x))) *
              Real.exp (P / (2 * x)) +
            -(4 / P) * x * Real.sqrt x *
              (Real.exp (P / (2 * x)) * (P * (-2 / (2 * x) ^ 2)))) x :=
    h12.mul hexp
  have hval :
      (-(4 / P) * Real.sqrt x + -(4 / P) * x * (1 / (2 * Real.sqrt x))) *
            Real.exp (P / (2 * x)) +
          -(4 / P) * x * Real.sqrt x *
            (Real.exp (P / (2 * x)) * (P * (-2 / (2 * x) ^ 2))) =
        2 * (1 - 3 * x / P) * tailIntegrand P x := by
    unfold tailIntegrand
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    field_simp [hPne, hxne, hsqrt_ne]
    nlinarith [hsq]
  rwa [hval] at hprod

private lemma hasDerivAt_tailPhi2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt tailPhi2 (Real.exp 3 / Real.sqrt x) x := by
  have h : HasDerivAt tailPhi2 (2 * Real.exp 3 * (1 / (2 * Real.sqrt x))) x :=
    (Real.hasDerivAt_sqrt hx.ne').const_mul (2 * Real.exp 3)
  have hval : 2 * Real.exp 3 * (1 / (2 * Real.sqrt x)) = Real.exp 3 / Real.sqrt x := by
    have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp [hsqrt_ne]
  rwa [hval] at h

private lemma tailPhi1_slope_ge {P a b c : ℝ} (hP : 0 < P) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ P / 6) (hc : ∀ x ∈ Set.Ioo a b, c ≤ tailIntegrand P x) :
    c * (b - a) ≤ tailPhi1 P b - tailPhi1 P a := by
  let g : ℝ → ℝ := fun x => tailPhi1 P x - c * x
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt g (2 * (1 - 3 * x / P) * tailIntegrand P x - c) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    exact (hasDerivAt_tailPhi1 hP hx0).sub (by simpa using (hasDerivAt_id x).const_mul c)
  have hmono : MonotoneOn g (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hx_le : x ≤ P / 6 := le_trans hx.2.le hb
      have hfac : 1 ≤ 2 * (1 - 3 * x / P) := by
        have h3 : 3 * x / P ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hP (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
      have hf_ge : c ≤ tailIntegrand P x := hc x hx
      have hf_nonneg : 0 ≤ tailIntegrand P x := tailIntegrand_nonneg P x
      nlinarith
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g] at hle
  linarith

private lemma tailPhi2_slope_ge {P a b c : ℝ} (hP : 0 < P) (ha : P / 6 ≤ a) (hab : a ≤ b)
    (hc : ∀ x ∈ Set.Ioo a b, c ≤ tailIntegrand P x) :
    c * (b - a) ≤ tailPhi2 b - tailPhi2 a := by
  let g : ℝ → ℝ := fun x => tailPhi2 x - c * x
  have ha0 : 0 < a := lt_of_lt_of_le (by linarith) ha
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt g (Real.exp 3 / Real.sqrt x - c) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
    exact (hasDerivAt_tailPhi2 hx0).sub (by simpa using (hasDerivAt_id x).const_mul c)
  have hmono : MonotoneOn g (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hx_ge : P / 6 ≤ x := le_trans ha hx.1.le
      have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1.le
      have hexp : Real.exp (P / (2 * x)) ≤ Real.exp 3 := by
        apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hf_le : tailIntegrand P x ≤ Real.exp 3 / Real.sqrt x :=
        div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg x)
      have hf_ge : c ≤ tailIntegrand P x := hc x hx
      linarith
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g] at hle
  linarith

private lemma tailMajorant_monotoneOn {P : ℝ} (hP : 0 < P) :
    MonotoneOn (tailMajorant P) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  by_cases hb1 : b ≤ P / 6
  · have ha1 : a ≤ P / 6 := le_trans hab hb1
    simp only [tailMajorant, ha1, hb1, ↓reduceIte]
    have h := tailPhi1_slope_ge hP ha0 hab hb1 (c := 0) fun x _ => tailIntegrand_nonneg P x
    linarith
  · push Not at hb1
    by_cases ha1 : a ≤ P / 6
    · simp only [tailMajorant, ha1, not_le.mpr hb1, ↓reduceIte]
      have h1 := tailPhi1_slope_ge hP ha0 ha1 le_rfl (c := 0) fun x _ => tailIntegrand_nonneg P x
      have h2 := tailPhi2_slope_ge hP le_rfl hb1.le (c := 0) fun x _ => tailIntegrand_nonneg P x
      linarith
    · push Not at ha1
      simp only [tailMajorant, not_le.mpr ha1, not_le.mpr hb1, ↓reduceIte]
      have h := tailPhi2_slope_ge hP ha1.le hab (c := 0) fun x _ => tailIntegrand_nonneg P x
      linarith

private lemma tailIntegrand_le_tailMajorant_diff {P : ℝ} (hP : 0 < P) {m : ℕ} (hm : 2 ≤ m) :
    tailIntegrand P (m : ℝ) ≤ tailMajorant P (m : ℝ) - tailMajorant P ((m - 1 : ℕ) : ℝ) := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    exact_mod_cast (by omega : 0 < m - 1)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  set a : ℝ := ((m - 1 : ℕ) : ℝ)
  set b : ℝ := (m : ℝ)
  have hba : b - a = 1 := by simp [a, b, hcast]
  have hab : a ≤ b := by linarith
  have hanti : ∀ x ∈ Set.Ioo a b, tailIntegrand P b ≤ tailIntegrand P x := by
    intro x hx
    exact tailIntegrand_antitoneOn hP (lt_trans hm1_pos hx.1) (lt_of_lt_of_le hm1_pos hab) hx.2.le
  by_cases hb1 : b ≤ P / 6
  · have ha1 : a ≤ P / 6 := le_trans hab hb1
    simp only [tailMajorant, ha1, hb1, ↓reduceIte]
    have h := tailPhi1_slope_ge hP hm1_pos hab hb1 hanti
    rw [hba, mul_one] at h
    linarith
  · push Not at hb1
    by_cases ha1 : a ≤ P / 6
    · simp only [tailMajorant, ha1, not_le.mpr hb1, ↓reduceIte]
      have h1 : tailIntegrand P b * (P / 6 - a) ≤ tailPhi1 P (P / 6) - tailPhi1 P a :=
        tailPhi1_slope_ge hP hm1_pos ha1 le_rfl fun x hx =>
          hanti x ⟨hx.1, lt_trans hx.2 hb1⟩
      have h2 : tailIntegrand P b * (b - P / 6) ≤ tailPhi2 b - tailPhi2 (P / 6) :=
        tailPhi2_slope_ge hP le_rfl hb1.le fun x hx =>
          hanti x ⟨lt_of_le_of_lt ha1 hx.1, hx.2⟩
      have hsum : tailIntegrand P b * (P / 6 - a) + tailIntegrand P b * (b - P / 6) =
          tailIntegrand P b := by
        calc
          tailIntegrand P b * (P / 6 - a) + tailIntegrand P b * (b - P / 6)
              = tailIntegrand P b * (b - a) := by ring
          _ = tailIntegrand P b := by rw [hba, mul_one]
      linarith
    · push Not at ha1
      simp only [tailMajorant, not_le.mpr ha1, not_le.mpr hb1, ↓reduceIte]
      have h := tailPhi2_slope_ge hP ha1.le hab hanti
      rw [hba, mul_one] at h
      linarith

private lemma tailMajorant_diff_le {P u_cut a b : ℝ} (hP : 0 < P) (hu : 6 < u_cut)
    (ha : P / u_cut < a) (hb : 0 < b) :
    tailMajorant P b - tailMajorant P a ≤
      Real.sqrt (P / 2) *
        (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
          2 * Real.exp 3 * Real.sqrt (2 * b / P)) := by
  have hu0 : 0 < u_cut := by linarith
  have hPu_pos : 0 < P / u_cut := div_pos hP hu0
  have hPu_lt : P / u_cut < P / 6 := div_lt_div_of_pos_left hP (by norm_num) hu
  have hmono : tailMajorant P (P / u_cut) ≤ tailMajorant P a :=
    tailMajorant_monotoneOn hP hPu_pos (lt_trans hPu_pos ha) ha.le
  have hPhi1_neg : ∀ x, 0 < x → tailPhi1 P x ≤ 0 := by
    intro x hx
    unfold tailPhi1
    have h1 : 0 ≤ (4 / P) * x * Real.sqrt x * Real.exp (P / (2 * x)) := by positivity
    linarith
  have hPhi2_nonneg : ∀ x, 0 ≤ tailPhi2 x := by
    intro x
    unfold tailPhi2
    positivity
  have hstep1 : tailMajorant P b - tailMajorant P (P / u_cut) ≤
      -tailPhi1 P (P / u_cut) + tailPhi2 b := by
    have hPu_le : P / u_cut ≤ P / 6 := hPu_lt.le
    by_cases hb1 : b ≤ P / 6
    · simp only [tailMajorant, hPu_le, hb1, ↓reduceIte]
      have h1 := hPhi1_neg b hb
      have h2 := hPhi2_nonneg b
      linarith
    · simp only [tailMajorant, hPu_le, hb1, ↓reduceIte]
      have h1 := hPhi1_neg (P / 6) (by positivity)
      have h2 := hPhi2_nonneg (P / 6)
      linarith
  have hterm1 :
      -tailPhi1 P (P / u_cut) =
        Real.sqrt (P / 2) * (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2)) := by
    unfold tailPhi1
    have harg : P / (2 * (P / u_cut)) = u_cut / 2 := by
      field_simp [hP.ne', hu0.ne']
    rw [harg]
    have hrpow : (u_cut / 2) ^ ((3 : ℝ) / 2) = (u_cut / 2) * Real.sqrt (u_cut / 2) := by
      have h32 : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
      rw [h32, Real.rpow_add (by positivity : (0 : ℝ) < u_cut / 2), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsq_Pu : Real.sqrt (P / u_cut) = Real.sqrt P / Real.sqrt u_cut :=
      Real.sqrt_div hP.le u_cut
    have hsq_P2 : Real.sqrt (P / 2) = Real.sqrt P / Real.sqrt 2 :=
      Real.sqrt_div hP.le 2
    have hsq_u2 : Real.sqrt (u_cut / 2) = Real.sqrt u_cut / Real.sqrt 2 :=
      Real.sqrt_div hu0.le 2
    rw [hsq_Pu, hsq_P2, hsq_u2]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsqu_ne : Real.sqrt u_cut ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
    field_simp [hP.ne', hu0.ne', hsq2_ne, hsqu_ne]
    ring
  have hterm2 :
      tailPhi2 b = Real.sqrt (P / 2) * (2 * Real.exp 3 * Real.sqrt (2 * b / P)) := by
    unfold tailPhi2
    have hmul : Real.sqrt (P / 2) * Real.sqrt (2 * b / P) = Real.sqrt b := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ P / 2)]
      congr 1
      field_simp [hP.ne']
    calc
      2 * Real.exp 3 * Real.sqrt b
          = 2 * Real.exp 3 * (Real.sqrt (P / 2) * Real.sqrt (2 * b / P)) := by rw [hmul]
      _ = Real.sqrt (P / 2) * (2 * Real.exp 3 * Real.sqrt (2 * b / P)) := by ring
  linarith [hmono, hstep1, hterm1, hterm2]

private lemma sum_Icc_sub_pred {a b : ℕ} (hab : a ≤ b) (H : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc a b, (H m - H (m - 1)) = H b - H (a - 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc a k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    ring

end TailCalculus

/-- Sharper tail sum bound (with exact factor `√(P / 2)`) for the tail
`m ∈ [⌊P / u_cut⌋ + 2, M_tot]`. -/
theorem tail_exp_div_sqrt_sum_le {M_tot : ℕ} {P u_cut : ℝ} (hu : 6 < u_cut) (hP : u_cut ≤ P) :
    ∑ m ∈ Finset.Icc (Nat.floor (P / u_cut) + 2) M_tot,
        Real.exp (P / (2 * (m : ℝ))) / Real.sqrt (m : ℝ) ≤
      Real.sqrt (P / 2) *
        (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
          2 * Real.exp 3 * Real.sqrt (2 * (M_tot : ℝ) / P)) := by
  have hu0 : 0 < u_cut := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le hu0 hP
  set m₀ : ℕ := Nat.floor (P / u_cut)
  by_cases hle : m₀ + 2 ≤ M_tot
  · have hstep :
        ∑ m ∈ Finset.Icc (m₀ + 2) M_tot,
            Real.exp (P / (2 * (m : ℝ))) / Real.sqrt (m : ℝ) ≤
          ∑ m ∈ Finset.Icc (m₀ + 2) M_tot,
            (tailMajorant P (m : ℝ) - tailMajorant P ((m - 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm2 : 2 ≤ m := by
        have := (Finset.mem_Icc.mp hm).1
        omega
      exact tailIntegrand_le_tailMajorant_diff hP0 hm2
    have htelesc :
        ∑ m ∈ Finset.Icc (m₀ + 2) M_tot,
            (tailMajorant P (m : ℝ) - tailMajorant P ((m - 1 : ℕ) : ℝ)) =
          tailMajorant P (M_tot : ℝ) - tailMajorant P ((m₀ + 1 : ℕ) : ℝ) := by
      have h := sum_Icc_sub_pred (a := m₀ + 2) (b := M_tot) hle
        (fun k => tailMajorant P (k : ℝ))
      simpa using h
    have ha : P / u_cut < ((m₀ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (P / u_cut)
    have hb : (0 : ℝ) < (M_tot : ℝ) := by
      exact_mod_cast (by omega : 0 < M_tot)
    exact le_trans hstep (htelesc ▸ tailMajorant_diff_le hP0 hu ha hb)
  · have hempty : Finset.Icc (m₀ + 2) M_tot = ∅ := Finset.Icc_eq_empty hle
    rw [hempty, Finset.sum_empty]
    positivity

/-- Sharper unified prefix `∑ √(q_m)` tail bound (retaining the exact factor `√(P / 2)`). -/
theorem prefix_sqrt_sum_le_sharp {M_tot : ℕ} {C_k P u_cut : ℝ} (q : ℕ → ℝ)
    (hCk : 0 ≤ C_k) (hu : 6 < u_cut) (hP : u_cut ≤ P)
    (hq_nonneg : ∀ m ∈ Finset.Icc 1 M_tot, 0 ≤ q m)
    (hq_bound : ∀ m ∈ Finset.Icc 1 M_tot,
      q m ≤ (C_k / (m : ℝ)) * Real.exp (P / (m : ℝ))) :
    ∑ m ∈ Finset.Icc 1 M_tot, Real.sqrt (q m) ≤
      Real.sqrt ((P / u_cut) * ∑ m ∈ Finset.Icc 1 M_tot, q m) +
        Real.sqrt C_k *
          (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2) +
            Real.sqrt (P / 2) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
                2 * Real.exp 3 * Real.sqrt (2 * (M_tot : ℝ) / P))) := by
  have hu0 : 0 < u_cut := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le hu0 hP
  have hPu_nonneg : 0 ≤ P / u_cut := div_nonneg hP0.le hu0.le
  set m₀ : ℕ := Nat.floor (P / u_cut)
  have hm₀_le : (m₀ : ℝ) ≤ P / u_cut := Nat.floor_le hPu_nonneg
  have htr_nonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 M_tot, q m :=
    Finset.sum_nonneg hq_nonneg
  have hcs_aux : ∀ k : ℕ, k ≤ M_tot → k ≤ m₀ →
      ∑ m ∈ Finset.Icc 1 k, Real.sqrt (q m) ≤
        Real.sqrt ((P / u_cut) * ∑ m ∈ Finset.Icc 1 M_tot, q m) := by
    intro k hkM hkm₀
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 k)
      (fun _ => (1 : ℝ)) (fun m => Real.sqrt (q m))
    have hcard : ∑ _m ∈ Finset.Icc 1 k, (1 : ℝ) ^ 2 = (k : ℝ) := by
      simp [Nat.card_Icc]
    have hsq_sum :
        ∑ m ∈ Finset.Icc 1 k, (Real.sqrt (q m)) ^ 2 = ∑ m ∈ Finset.Icc 1 k, q m := by
      refine Finset.sum_congr rfl fun m hm => Real.sq_sqrt ?_
      exact hq_nonneg m (Finset.Icc_subset_Icc_right hkM hm)
    have hsum_le : ∑ m ∈ Finset.Icc 1 k, q m ≤ ∑ m ∈ Finset.Icc 1 M_tot, q m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hkM)
        fun m hm _ => hq_nonneg m hm
    have hk_le : (k : ℝ) ≤ P / u_cut := le_trans (by exact_mod_cast hkm₀) hm₀_le
    have hsq_le :
        (∑ m ∈ Finset.Icc 1 k, Real.sqrt (q m)) ^ 2 ≤
          (P / u_cut) * ∑ m ∈ Finset.Icc 1 M_tot, q m := by
      have h1 : (∑ m ∈ Finset.Icc 1 k, Real.sqrt (q m)) ^ 2 ≤
          (k : ℝ) * ∑ m ∈ Finset.Icc 1 k, q m := by
        simpa [hcard, hsq_sum] using hcs
      exact le_trans h1 (mul_le_mul hk_le hsum_le (Finset.sum_nonneg fun m hm =>
        hq_nonneg m (Finset.Icc_subset_Icc_right hkM hm)) hPu_nonneg)
    exact Real.le_sqrt_of_sq_le hsq_le
  by_cases hM : M_tot ≤ m₀
  · have h1 := hcs_aux M_tot le_rfl hM
    have h2 : 0 ≤ Real.sqrt C_k *
        (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2) +
          Real.sqrt (P / 2) *
            (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
              2 * Real.exp 3 * Real.sqrt (2 * (M_tot : ℝ) / P))) := by
      positivity
    linarith
  · push Not at hM
    have hprefix : ∑ m ∈ Finset.Icc 1 m₀, Real.sqrt (q m) ≤
        Real.sqrt ((P / u_cut) * ∑ m ∈ Finset.Icc 1 M_tot, q m) :=
      hcs_aux m₀ hM.le le_rfl
    have hsplit1 :
        ∑ m ∈ Finset.Icc 1 M_tot, Real.sqrt (q m) =
          (∑ m ∈ Finset.Icc 1 m₀, Real.sqrt (q m)) +
            Real.sqrt (q (m₀ + 1)) +
            ∑ m ∈ Finset.Icc (m₀ + 2) M_tot, Real.sqrt (q m) := by
      have hA : Finset.Icc 1 M_tot = Finset.Icc 1 m₀ ∪ Finset.Icc (m₀ + 1) M_tot := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisjA : Disjoint (Finset.Icc 1 m₀) (Finset.Icc (m₀ + 1) M_tot) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_Icc] at hm1 hm2
        omega
      have hB : Finset.Icc (m₀ + 1) M_tot =
          insert (m₀ + 1) (Finset.Icc (m₀ + 2) M_tot) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmemB : m₀ + 1 ∉ Finset.Icc (m₀ + 2) M_tot := by
        simp only [Finset.mem_Icc]
        omega
      rw [hA, Finset.sum_union hdisjA, hB, Finset.sum_insert hnotmemB, add_assoc]
    have hsqrt_exp : ∀ t : ℝ, Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
      intro t
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
      ring_nf
    have hterm_m0_1 :
        Real.sqrt (q (m₀ + 1)) ≤
          Real.sqrt C_k * (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2)) := by
      have hmem : m₀ + 1 ∈ Finset.Icc 1 M_tot := Finset.mem_Icc.mpr ⟨by omega, hM⟩
      have hbd := hq_bound (m₀ + 1) hmem
      have hm1_gt : P / u_cut < ((m₀ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one (P / u_cut)
      have hm1_pos : (0 : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := lt_trans (div_pos hP0 hu0) hm1_gt
      have hinv_le : (((m₀ + 1 : ℕ) : ℝ))⁻¹ ≤ u_cut / P := by
        have h1 : (P / u_cut)⁻¹ = u_cut / P := inv_div P u_cut
        rw [← h1]
        exact inv_anti₀ (div_pos hP0 hu0) hm1_gt.le
      have hdiv_le : P / ((m₀ + 1 : ℕ) : ℝ) ≤ u_cut := by
        rw [div_le_iff₀ hm1_pos]
        have := (div_lt_iff₀ hu0).mp hm1_gt
        linarith
      have hq_le' : q (m₀ + 1) ≤ C_k * (u_cut / P) * Real.exp u_cut := by
        calc
          q (m₀ + 1) ≤ (C_k / ((m₀ + 1 : ℕ) : ℝ)) * Real.exp (P / ((m₀ + 1 : ℕ) : ℝ)) := hbd
          _ = C_k * (((m₀ + 1 : ℕ) : ℝ))⁻¹ * Real.exp (P / ((m₀ + 1 : ℕ) : ℝ)) := by
                rw [div_eq_mul_inv]
          _ ≤ C_k * (u_cut / P) * Real.exp u_cut := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hinv_le hCk
                · exact Real.exp_le_exp.mpr hdiv_le
                · positivity
                · positivity
      calc
        Real.sqrt (q (m₀ + 1)) ≤ Real.sqrt (C_k * (u_cut / P) * Real.exp u_cut) :=
          Real.sqrt_le_sqrt hq_le'
        _ = Real.sqrt C_k * (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2)) := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ C_k * (u_cut / P)),
            Real.sqrt_mul hCk, hsqrt_exp, mul_assoc]
    have htail :
        ∑ m ∈ Finset.Icc (m₀ + 2) M_tot, Real.sqrt (q m) ≤
          Real.sqrt C_k *
            (Real.sqrt (P / 2) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
                2 * Real.exp 3 * Real.sqrt (2 * (M_tot : ℝ) / P))) := by
      have hpt :
          ∑ m ∈ Finset.Icc (m₀ + 2) M_tot, Real.sqrt (q m) ≤
            Real.sqrt C_k *
              ∑ m ∈ Finset.Icc (m₀ + 2) M_tot,
                Real.exp (P / (2 * (m : ℝ))) / Real.sqrt (m : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hmem : m ∈ Finset.Icc 1 M_tot := by
          have := Finset.mem_Icc.mp hm
          exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        have hbd := hq_bound m hmem
        have h1 : Real.sqrt (q m) ≤ Real.sqrt ((C_k / (m : ℝ)) * Real.exp (P / (m : ℝ))) :=
          Real.sqrt_le_sqrt hbd
        have h2 :
            Real.sqrt ((C_k / (m : ℝ)) * Real.exp (P / (m : ℝ))) =
              Real.sqrt C_k * (Real.exp (P / (2 * (m : ℝ))) / Real.sqrt (m : ℝ)) := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ C_k / (m : ℝ)),
            Real.sqrt_div hCk, hsqrt_exp]
          have hdiv : P / (m : ℝ) / 2 = P / (2 * (m : ℝ)) := by
            rw [div_div, mul_comm]
          rw [hdiv]
          ring
        linarith
      exact le_trans hpt
        (mul_le_mul_of_nonneg_left (tail_exp_div_sqrt_sum_le hu hP) (Real.sqrt_nonneg C_k))
    rw [hsplit1]
    linarith

/-- Unified prefix `∑ √(q_m)` tail bound for a 1-indexed sequence. -/
theorem prefix_sqrt_sum_le {M_tot : ℕ} {C_k P u_cut : ℝ} (q : ℕ → ℝ)
    (hCk : 0 ≤ C_k) (hu : 6 < u_cut) (hP : u_cut ≤ P)
    (hq_nonneg : ∀ m ∈ Finset.Icc 1 M_tot, 0 ≤ q m)
    (hq_bound : ∀ m ∈ Finset.Icc 1 M_tot,
      q m ≤ (C_k / (m : ℝ)) * Real.exp (P / (m : ℝ))) :
    ∑ m ∈ Finset.Icc 1 M_tot, Real.sqrt (q m) ≤
      Real.sqrt ((P / u_cut) * ∑ m ∈ Finset.Icc 1 M_tot, q m) +
        Real.sqrt C_k *
          (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2) +
            Real.sqrt (2 * P) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
                2 * Real.exp 3 * Real.sqrt (2 * (M_tot : ℝ) / P))) := by
  have hsharp := prefix_sqrt_sum_le_sharp q hCk hu hP hq_nonneg hq_bound
  have hu0 : 0 < u_cut := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le hu0 hP
  have hsq_le : Real.sqrt (P / 2) ≤ Real.sqrt (2 * P) :=
    Real.sqrt_le_sqrt (by linarith)
  have hpar_nonneg :
      0 ≤ 2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
        2 * Real.exp 3 * Real.sqrt (2 * (M_tot : ℝ) / P) := by
    positivity
  have hmul :
      Real.sqrt C_k *
        (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2) +
          Real.sqrt (P / 2) *
            (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
              2 * Real.exp 3 * Real.sqrt (2 * (M_tot : ℝ) / P))) ≤
      Real.sqrt C_k *
        (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2) +
          Real.sqrt (2 * P) *
            (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
              2 * Real.exp 3 * Real.sqrt (2 * (M_tot : ℝ) / P))) := by
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg C_k)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq_le hpar_nonneg)
  linarith

/-- Unified prefix `∑ √(q_i)` tail bound for a vector `q : Fin n → ℝ`
supported on `H_tot` and dominated by `d : Fin n → ℝ` whose nonincreasing sort via `σ` satisfies
the prefix bound. -/
theorem finset_support_sqrt_sum_le_of_perm {n : ℕ} {C_k P u_cut : ℝ}
    (H_tot : Finset (Fin n)) (q d : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hCk : 0 ≤ C_k) (hu : 6 < u_cut) (hP : u_cut ≤ P)
    (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq_supp : ∀ i, i ∉ H_tot → q i = 0)
    (hq_le : ∀ i ∈ H_tot, q i ≤ d i)
    (hd_anti : Antitone (d ∘ σ))
    (hd_bound : ∀ j : Fin n,
      d (σ j) ≤ (C_k / ((j : ℕ) + 1 : ℝ)) * Real.exp (P / ((j : ℕ) + 1 : ℝ))) :
    ∑ i : Fin n, Real.sqrt (q i) ≤
      Real.sqrt ((P / u_cut) * ∑ i : Fin n, q i) +
        Real.sqrt C_k *
          (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2) +
            Real.sqrt (2 * P) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
                2 * Real.exp 3 * Real.sqrt (2 * (H_tot.card : ℝ) / P))) := by
  let S : Finset (Fin n) := H_tot.map σ.symm.toEmbedding
  have hScard : S.card = H_tot.card := Finset.card_map _
  let e : Fin H_tot.card ≃o S := S.orderIsoOfFin hScard
  let idx : ℕ → Option (Fin n) := fun m =>
    if h : 1 ≤ m ∧ m ≤ H_tot.card then some (σ (e ⟨m - 1, by omega⟩).val) else none
  let q_ord : ℕ → ℝ := fun m =>
    match idx m with
    | some i => q i
    | none => 0
  have hstrict : StrictMono fun k : Fin H_tot.card => ((e k).val : ℕ) := by
    intro a b hab
    exact e.strictMono hab
  have hge : ∀ k : Fin H_tot.card, (k : ℕ) ≤ ((e k).val : ℕ) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : ((e ⟨k, by omega⟩).val : ℕ) < ((e ⟨k + 1, hk⟩).val : ℕ) :=
        hstrict (show (⟨k, by omega⟩ : Fin H_tot.card) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      have hprev := ih (by omega)
      dsimp at hprev ⊢
      omega
  have hmem_H : ∀ k : Fin H_tot.card, σ (e k).val ∈ H_tot := by
    intro k
    have hS : (e k).val ∈ S := (e k).property
    rcases Finset.mem_map.mp hS with ⟨a, ha, hEq⟩
    have : σ (e k).val = a := by
      simpa using congrArg σ hEq.symm
    rwa [this]
  have hsum_eq : ∀ f : ℝ → ℝ, f 0 = 0 →
      ∑ i : Fin n, f (q i) = ∑ m ∈ Finset.Icc 1 H_tot.card, f (q_ord m) := by
    intro f hf0
    have h1 : ∑ i : Fin n, f (q i) = ∑ i ∈ H_tot, f (q i) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ H_tot)
      intro i _ hi
      rw [hq_supp i hi, hf0]
    rw [h1]
    have h2 : ∑ i ∈ H_tot, f (q i) = ∑ k : Fin H_tot.card, f (q (σ (e k).val)) := by
      have hmap : ∑ i ∈ H_tot, f (q i) = ∑ j ∈ S, f (q (σ j)) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hmap]
      symm
      refine Finset.sum_bij (fun (k : Fin H_tot.card) _ => (e k).val)
        (fun k _ => (e k).property)
        (fun a _ b _ h => e.injective (Subtype.ext h))
        (fun j hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    rw [h2]
    symm
    refine Finset.sum_bij
      (fun m hm => (⟨m - 1, by
        have := Finset.mem_Icc.mp hm
        omega⟩ : Fin H_tot.card))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        have hval := congrArg Fin.val h
        dsimp at hval
        omega)
      (fun k _ => ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
        apply Fin.ext
        simp⟩)
      (fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        simp [q_ord, idx, hm'.1, hm'.2])
  have hsqrt_sum : ∑ i : Fin n, Real.sqrt (q i) =
      ∑ m ∈ Finset.Icc 1 H_tot.card, Real.sqrt (q_ord m) :=
    hsum_eq Real.sqrt Real.sqrt_zero
  have hq_sum : ∑ i : Fin n, q i = ∑ m ∈ Finset.Icc 1 H_tot.card, q_ord m :=
    hsum_eq id rfl
  rw [hsqrt_sum, hq_sum]
  refine prefix_sqrt_sum_le q_ord hCk hu hP ?_ ?_
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    simp only [q_ord, idx, hm'.1, hm'.2, and_self, ↓reduceDIte]
    exact hq_nonneg _
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    simp only [q_ord, idx, hm'.1, hm'.2, and_self, ↓reduceDIte]
    set k : Fin H_tot.card := ⟨m - 1, by omega⟩
    have hm_le_n : m - 1 < n := lt_of_le_of_lt (hge k) (e k).val.isLt
    set j₀ : Fin n := ⟨m - 1, hm_le_n⟩
    have hj_le : j₀ ≤ (e k).val := hge k
    have hj_cast : ((j₀ : ℕ) + 1 : ℝ) = (m : ℝ) := by
      have : j₀.val + 1 = m := by
        dsimp [j₀]
        omega
      exact_mod_cast this
    calc
      q (σ (e k).val) ≤ d (σ (e k).val) := hq_le _ (hmem_H k)
      _ ≤ d (σ j₀) := hd_anti hj_le
      _ ≤ (C_k / ((j₀ : ℕ) + 1 : ℝ)) * Real.exp (P / ((j₀ : ℕ) + 1 : ℝ)) := hd_bound j₀
      _ = (C_k / (m : ℝ)) * Real.exp (P / (m : ℝ)) := by rw [hj_cast]

/-- Order-independent form of the unified prefix `∑ √(q_i)` tail bound: if every nonempty
subset `S ⊆ Fin n` contains an element `i`
with `d i ≤ (C_k / S.card) * exp (P / S.card)`, then the unified prefix `∑ √(q_i)` bound holds. -/
theorem finset_support_sqrt_sum_le_of_min_le {n : ℕ} {C_k P u_cut : ℝ}
    (H_tot : Finset (Fin n)) (q d : Fin n → ℝ)
    (hCk : 0 ≤ C_k) (hu : 6 < u_cut) (hP : u_cut ≤ P)
    (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq_supp : ∀ i, i ∉ H_tot → q i = 0)
    (hq_le : ∀ i ∈ H_tot, q i ≤ d i)
    (hd_bound : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ i ∈ S, d i ≤ (C_k / (S.card : ℝ)) * Real.exp (P / (S.card : ℝ))) :
    ∑ i : Fin n, Real.sqrt (q i) ≤
      Real.sqrt ((P / u_cut) * ∑ i : Fin n, q i) +
        Real.sqrt C_k *
          (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2) +
            Real.sqrt (2 * P) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
                2 * Real.exp 3 * Real.sqrt (2 * (H_tot.card : ℝ) / P))) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => OrderDual.toDual (d i))
  have hd_anti : Antitone (d ∘ σ) := by
    intro a b hab
    exact Tuple.monotone_sort (fun i => OrderDual.toDual (d i)) hab
  refine finset_support_sqrt_sum_le_of_perm H_tot q d σ hCk hu hP hq_nonneg hq_supp hq_le
    hd_anti ?_
  intro j
  let pref : Finset (Fin n) := Finset.univ.filter fun k : Fin n => k ≤ j
  let S : Finset (Fin n) := pref.map σ.toEmbedding
  have hpref_card : pref.card = (j : ℕ) + 1 := by
    have hbij : pref = (Finset.Iic j) := by
      ext k
      simp [pref]
    rw [hbij, Fin.card_Iic]
  have hScard : S.card = (j : ℕ) + 1 := by
    rw [Finset.card_map, hpref_card]
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, hScard]
    omega
  rcases hd_bound S hSne with ⟨i, hiS, hid⟩
  rcases Finset.mem_map.mp hiS with ⟨k, hk, rfl⟩
  have hkj : k ≤ j := (Finset.mem_filter.mp hk).2
  have hd_le : d (σ j) ≤ d (σ k) := hd_anti hkj
  rw [hScard] at hid
  push_cast at hid
  exact le_trans hd_le hid

/-- Matrix-diagonal convenience form of the unified prefix `∑ √(q_i)` tail bound in terms of
`Q_tot.trace.re`. -/
theorem matrix_diag_sqrt_sum_le_of_perm {n : ℕ} {C_k P u_cut : ℝ}
    (H_tot : Finset (Fin n)) (Q_tot : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hQ_tot : Q_tot.PosSemidef)
    (hCk : 0 ≤ C_k) (hu : 6 < u_cut) (hP : u_cut ≤ P)
    (hsupp : ∀ i, i ∉ H_tot → (Q_tot i i).re = 0)
    (hle : ∀ i ∈ H_tot, (Q_tot i i).re ≤ d i)
    (hd_anti : Antitone (d ∘ σ))
    (hd_bound : ∀ j : Fin n,
      d (σ j) ≤ (C_k / ((j : ℕ) + 1 : ℝ)) * Real.exp (P / ((j : ℕ) + 1 : ℝ))) :
    ∑ i : Fin n, Real.sqrt (Q_tot i i).re ≤
      Real.sqrt ((P / u_cut) * Q_tot.trace.re) +
        Real.sqrt C_k *
          (Real.sqrt (u_cut / P) * Real.exp (u_cut / 2) +
            Real.sqrt (2 * P) *
              (2 * Real.exp (u_cut / 2) / (u_cut / 2) ^ ((3 : ℝ) / 2) +
                2 * Real.exp 3 * Real.sqrt (2 * (H_tot.card : ℝ) / P))) := by
  have htr : ∑ i : Fin n, (Q_tot i i).re = Q_tot.trace.re := by
    simp [Matrix.trace, Complex.re_sum]
  rw [← htr]
  exact finset_support_sqrt_sum_le_of_perm H_tot (fun i => (Q_tot i i).re) d σ hCk hu hP
    (fun i => (Complex.nonneg_iff.mp (hQ_tot.diag_nonneg (i := i))).1)
    hsupp hle hd_anti hd_bound

end Lieb
