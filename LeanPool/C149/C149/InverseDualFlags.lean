/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.InverseDualQR
public import LeanPool.C149.C149.BoundaryGeometry

/-! # Inverse-dual spectral flags

An invertible triangular QR factor determines the support projection at each cutoff.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

namespace C149.InverseDualFlags

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An explicit two-sided range factorization identifies the existing total
positive-Gram support projection, including rank zero. -/
lemma gramSupportProjection_eq_of_factorization
    (B H C : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hHB : H * B = B) (hfac : H = B * C) :
    C149.SpectralGapConcrete.gramSupportProjection B = H := by
  have hBstarH : Bᴴ * H = Bᴴ := by
    have hh := congrArg Matrix.conjTranspose hHB
    simpa only [conjTranspose_mul, hH.eq] using hh
  have hFP : (B * Bᴴ) * (1 - H) = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hBstarH, sub_self, Matrix.mul_zero]
  have hfix (x : ι → ℂ) (hx : (B * Bᴴ) *ᵥ x = 0) : (1 - H) *ᵥ x = x := by
    have hBx : Bᴴ *ᵥ x = 0 := (Matrix.self_mul_conjTranspose_mulVec_eq_zero B x).mp hx
    have hfacstar : H = Cᴴ * Bᴴ := by
      have hh := congrArg Matrix.conjTranspose hfac
      simpa only [conjTranspose_mul, hH.eq] using hh
    have hHx : H *ᵥ x = 0 := by
      rw [hfacstar, ← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, hHx, sub_zero]
  have hK := C149.BoundaryGeometry.kernel_projection_unique
    (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
    (Matrix.isHermitian_one.sub hH) hFP hfix
  unfold C149.SpectralGapConcrete.gramSupportProjection
  rw [C149.BoundaryGeometry.zero_cutoff_eq_kernel
    (Matrix.posSemidef_self_mul_conjTranspose B), hK]
  abel

variable {n : ℕ}
open C149.InverseDualQR

lemma cutoffProjection_hermitian (lam : Fin (n + 1) → ℝ) (eps : ℝ) :
    (cutoffProjection lam eps).IsHermitian := by
  change (cutoffProjection lam eps)ᴴ = cutoffProjection lam eps
  ext i j
  by_cases hij : i = j
  · subst j
    simp [cutoffProjection, Matrix.conjTranspose_apply]
  · simp [cutoffProjection, Matrix.conjTranspose_apply, hij, Ne.symm hij]

lemma cutoffProjection_idempotent (lam : Fin (n + 1) → ℝ) (eps : ℝ) :
    cutoffProjection lam eps * cutoffProjection lam eps = cutoffProjection lam eps := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [cutoffProjection]
  · simp [cutoffProjection, hij]

/-- Exact identification of every cutoff support from one constructive QR.
Only triangularity and invertibility of the actual factor are used. -/
theorem qr_cutoff_support
    (lam : Fin (n + 1) → ℝ) (hmono : Monotone lam)
    (U E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hR : R.IsUpperTriangular) (hRunit : IsUnit R) (eps : ℝ) :
    C149.SpectralGapConcrete.gramSupportProjection
      ((U : Matrix _ _ ℂ) * R * cutoffProjection lam eps * (E : Matrix _ _ ℂ)ᴴ) =
      (U : Matrix _ _ ℂ) * cutoffProjection lam eps * (U : Matrix _ _ ℂ)ᴴ := by
  let D := cutoffProjection lam eps
  let u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U
  let e : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := E
  have hU : uᴴ * u = 1 := Unitary.coe_star_mul_self U
  have hE : eᴴ * e = 1 := Unitary.coe_star_mul_self E
  have hD : Dᴴ = D := (cutoffProjection_hermitian lam eps).eq
  have hD2 : D * D = D := cutoffProjection_idempotent lam eps
  have hRD : D * R * D = R * D := upper_preserves_cutoff lam hmono R hR eps
  let _ : Invertible R := hRunit.invertible
  have hRi : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  have hRiD : D * R⁻¹ * D = R⁻¹ * D := upper_preserves_cutoff lam hmono R⁻¹ hRi eps
  have hRRi : R * R⁻¹ = 1 := Matrix.mul_inv_of_invertible R
  have hRDRiD : R * D * R⁻¹ * D = D := by
    calc
      _ = R * (D * R⁻¹ * D) := by simp only [Matrix.mul_assoc]
      _ = R * (R⁻¹ * D) := by rw [hRiD]
      _ = D := by rw [← Matrix.mul_assoc, hRRi, Matrix.one_mul]
  let B := u * R * D * eᴴ
  let H := u * D * uᴴ
  let C := e * R⁻¹ * D * uᴴ
  have hH : H.IsHermitian := by
    change (u * D * uᴴ)ᴴ = u * D * uᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
  have hHB : H * B = B := by
    calc
      H * B = u * D * (uᴴ * u) * R * D * eᴴ := by simp only [H, B, Matrix.mul_assoc]
      _ = u * (D * R * D) * eᴴ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = B := by rw [hRD]; simp only [B, Matrix.mul_assoc]
  have hfac : H = B * C := by
    symm
    calc
      B * C = u * R * D * (eᴴ * e) * R⁻¹ * D * uᴴ := by simp only [B, C, Matrix.mul_assoc]
      _ = u * (R * D * R⁻¹ * D) * uᴴ := by rw [hE]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = H := by rw [hRDRiD]
  exact gramSupportProjection_eq_of_factorization B H C hH hHB hfac

/-- One unitary simultaneously identifies all inverse-dual spectral flags.
The QR factor and the flag equalities are constructed, not assumptions. -/
theorem ordered_inverse_dual_flags
    (lam : Fin (n + 1) → ℝ) (hmono : Monotone lam)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      ∀ eps : ℝ,
        C149.SpectralGapConcrete.gramSupportProjection
          ((Vᴴ)⁻¹ * ((E : Matrix _ _ ℂ) * cutoffProjection lam eps * (E : Matrix _ _ ℂ)ᴴ)) =
          (U : Matrix _ _ ℂ) * cutoffProjection lam eps * (U : Matrix _ _ ℂ)ᴴ := by
  let A := (Vᴴ)⁻¹ * (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  have hA : IsUnit A :=
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_conjTranspose V).mpr hV)).mul
      Unitary.isUnit_coe
  obtain ⟨U, R, hR, hRunit, hQR⟩ := exists_unitary_upper_isUnit A hA
  refine ⟨U, fun eps => ?_⟩
  have hh := qr_cutoff_support lam hmono U E R hR hRunit eps
  rw [hQR] at hh
  simpa only [A, Matrix.mul_assoc] using hh


end C149.InverseDualFlags
