/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ProfileDensity
public import LeanPool.C149.C149.ThresholdJoin
public import LeanPool.C149.C003B.SpectralBlockTrace

/-! # Spectral profiles and threshold coefficients for block references -/

@[expose] public section


noncomputable section
open Matrix Unitary C003B.QuantumEntropy
open scoped MatrixOrder ComplexOrder

namespace C149.BlockProfileJoin

variable {k : Type*} [Fintype k] [DecidableEq k]

private def blockUnitary (U V : unitary (Matrix k k ℂ)) :
    unitary (Matrix (k ⊕ k) (k ⊕ k) ℂ) :=
  ⟨fromBlocks (U : Matrix k k ℂ) 0 0 (V : Matrix k k ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · change (fromBlocks (U : Matrix k k ℂ) 0 0 (V : Matrix k k ℂ))ᴴ *
        fromBlocks (U : Matrix k k ℂ) 0 0 (V : Matrix k k ℂ) = 1
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      have hU : (U : Matrix k k ℂ)ᴴ * U = 1 := coe_star_mul_self U
      have hV : (V : Matrix k k ℂ)ᴴ * V = 1 := coe_star_mul_self V
      simpa only [conjTranspose_zero, mul_zero, zero_mul, add_zero, zero_add,
        hU, hV] using (fromBlocks_one (l := k) (m := k) (α := ℂ))
    · change fromBlocks (U : Matrix k k ℂ) 0 0 (V : Matrix k k ℂ) *
        (fromBlocks (U : Matrix k k ℂ) 0 0 (V : Matrix k k ℂ))ᴴ = 1
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      have hU : (U : Matrix k k ℂ) * Uᴴ = 1 := coe_mul_star_self U
      have hV : (V : Matrix k k ℂ) * Vᴴ = 1 := coe_mul_star_self V
      simpa only [conjTranspose_zero, mul_zero, zero_mul, add_zero, zero_add,
        hU, hV] using (fromBlocks_one (l := k) (m := k) (α := ℂ))⟩

private theorem block_spectral
    {A B : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    C149.PhysicalHS.reference A B =
      conjStarAlgAut ℂ _ (blockUnitary hA.eigenvectorUnitary hB.eigenvectorUnitary)
        (realDiagonal (Sum.elim hA.eigenvalues hB.eigenvalues)) := by
  have hAs : A = (hA.eigenvectorUnitary : Matrix k k ℂ) *
      realDiagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix k k ℂ)ᴴ := by
    simpa [realDiagonal, Function.comp_def, star_eq_conjTranspose,
      Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hBs : B = (hB.eigenvectorUnitary : Matrix k k ℂ) *
      realDiagonal hB.eigenvalues *
      (hB.eigenvectorUnitary : Matrix k k ℂ)ᴴ := by
    simpa [realDiagonal, Function.comp_def, star_eq_conjTranspose,
      Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  rw [conjStarAlgAut_apply]
  change fromBlocks A 0 0 B =
    fromBlocks (hA.eigenvectorUnitary : Matrix k k ℂ) 0 0
      (hB.eigenvectorUnitary : Matrix k k ℂ) *
    realDiagonal (Sum.elim hA.eigenvalues hB.eigenvalues) *
    (fromBlocks (hA.eigenvectorUnitary : Matrix k k ℂ) 0 0
      (hB.eigenvectorUnitary : Matrix k k ℂ))ᴴ
  rw [show realDiagonal (Sum.elim hA.eigenvalues hB.eigenvalues) =
      fromBlocks (realDiagonal hA.eigenvalues) 0 0
        (realDiagonal hB.eigenvalues) by
        ext i j
        cases i <;> cases j <;> simp [realDiagonal, Matrix.fromBlocks, Matrix.diagonal]]
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    mul_zero, zero_mul, add_zero, zero_add]
  rw [← hAs, ← hBs]

private theorem cfc_reference
    (f : ℝ → ℝ) {A B : Matrix k k ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfc f (C149.PhysicalHS.reference A B) =
      C149.PhysicalHS.reference (cfc f A) (cfc f B) := by
  rw [block_spectral hA hB,
    cfc_unitary_conjugate f _ (realDiagonal_isHermitian _), cfc_realDiagonal]
  rw [hA.cfc_eq f, hB.cfc_eq f]
  unfold C149.PhysicalHS.reference Matrix.IsHermitian.cfc
  rw [conjStarAlgAut_apply, conjStarAlgAut_apply, conjStarAlgAut_apply]
  change fromBlocks (hA.eigenvectorUnitary : Matrix k k ℂ) 0 0
      (hB.eigenvectorUnitary : Matrix k k ℂ) *
    realDiagonal (f ∘ Sum.elim hA.eigenvalues hB.eigenvalues) *
    (fromBlocks (hA.eigenvectorUnitary : Matrix k k ℂ) 0 0
      (hB.eigenvectorUnitary : Matrix k k ℂ))ᴴ =
    fromBlocks ((hA.eigenvectorUnitary : Matrix k k ℂ) *
      realDiagonal (f ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix k k ℂ)ᴴ) 0 0
      ((hB.eigenvectorUnitary : Matrix k k ℂ) *
      realDiagonal (f ∘ hB.eigenvalues) *
      (hB.eigenvectorUnitary : Matrix k k ℂ)ᴴ)
  rw [show realDiagonal (f ∘ Sum.elim hA.eigenvalues hB.eigenvalues) =
      fromBlocks (realDiagonal (f ∘ hA.eigenvalues)) 0 0
        (realDiagonal (f ∘ hB.eigenvalues)) by
        ext i j
        cases i <;> cases j <;> simp [realDiagonal, Matrix.fromBlocks, Matrix.diagonal]]
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    mul_zero, zero_mul, add_zero, zero_add]

private theorem lowProjection_eq_cfc
    {H : Matrix k k ℂ} (hH : H.IsHermitian) (t : ℝ) :
    C149.SpectralGap.lowSpectralProjection hH t =
      cfc (fun x : ℝ => if x ≤ t then 1 else 0) H := by
  rw [hH.cfc_eq]
  unfold C149.SpectralGap.lowSpectralProjection C003B.BlockGap.spectralProjection
    Matrix.IsHermitian.cfc
  congr 1
  ext i j
  by_cases hi : hH.eigenvalues i ≤ t <;>
    simp [Matrix.diagonal, hi, Finset.mem_filter, Function.comp_def]

/-- The DRE24 coefficient is Lipschitz along the permitted overlap interval.
The endpoint `q < 1` is essential for the source's uniform denominator. -/
theorem coefficient_lipschitz
    (c r q : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hr0 : 0 ≤ r) (hrq : r ≤ q) (hq1 : q < 1) :
    (1-c^2)/(1-c^2*q^2) - (1-c^2)/(1-c^2*r^2) ≤
      (2*c^2/(1-c^2))*(q-r) := by
  let a : ℝ := 1-c^2
  let dq : ℝ := 1-c^2*q^2
  let dr : ℝ := 1-c^2*r^2
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hr1 : r < 1 := lt_of_le_of_lt hrq hq1
  have hq0 : 0 ≤ q := le_trans hr0 hrq
  have hq2 : q^2 ≤ 1 := by nlinarith
  have hr2 : r^2 ≤ 1 := by nlinarith
  have hdq : a ≤ dq := by
    dsimp [a, dq]
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hq2)]
  have hdr : a ≤ dr := by
    dsimp [a, dr]
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hr2)]
  have hdqp : 0 < dq := lt_of_lt_of_le ha hdq
  have hdrp : 0 < dr := lt_of_lt_of_le ha hdr
  have hquad : q^2-r^2 ≤ 2*(q-r) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrq)
      (show 0 ≤ 2-q-r by linarith)]
  have hquad0 : 0 ≤ q^2-r^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrq) (by linarith : 0 ≤ q+r)]
  have hnum : 0 ≤ a*c^2*(q^2-r^2) := by positivity
  have hden : a*a ≤ dq*dr := by
    calc
      a*a ≤ dq*a := mul_le_mul_of_nonneg_right hdq ha.le
      _ ≤ dq*dr := mul_le_mul_of_nonneg_left hdr hdqp.le
  have hnumle : a*c^2*(q^2-r^2) ≤ a*c^2*(2*(q-r)) := by
    gcongr
  calc
    (1-c^2)/(1-c^2*q^2) - (1-c^2)/(1-c^2*r^2) =
        a*c^2*(q^2-r^2)/(dq*dr) := by
      change a/dq - a/dr = a*c^2*(q^2-r^2)/(dq*dr)
      field_simp [ne_of_gt hdqp, ne_of_gt hdrp]
      dsimp [a,dq,dr]
      ring
    _ ≤ a*c^2*(q^2-r^2)/(a*a) :=
      div_le_div_of_nonneg_left hnum (mul_pos ha ha) hden
    _ ≤ a*c^2*(2*(q-r))/(a*a) :=
      div_le_div_of_nonneg_right hnumle (mul_pos ha ha).le
    _ = (2*c^2/(1-c^2))*(q-r) := by
      dsimp [a]
      field_simp [ne_of_gt ha]

/-- Source equation (3.3): the actual finite-threshold coefficient differs
from the zero-threshold coefficient by at most `B_* eps`. -/
theorem threshold_coefficient_bound
    (c m M eps : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (heps : 0 ≤ eps) (hepsm : eps < m / 2) :
    let r := (M-m)/(M+m)
    let q := r + 4*eps/(M+m)
    (1-c^2)/(1-c^2*q^2) ≤
      (1-c^2)/(1-c^2*r^2) +
        (8*c^2/((1-c^2)*(M+m)))*eps := by
  intro r q
  have hsum : 0 < M+m := by linarith
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hmM) hsum.le
  have hrq : r ≤ q := by
    dsimp [q]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) heps) hsum.le)
  have hq1 : q < 1 := by
    exact C149.ApproxAngle.approximate_angle_lt_one m M eps hm hmM heps hepsm
  have h := coefficient_lipschitz c r q hc hc1 hr0 hrq hq1
  have hdiff : q-r = 4*eps/(M+m) := by dsimp [q]; ring
  rw [hdiff] at h
  have hres : (2*c^2/(1-c^2))*(4*eps/(M+m)) =
      (8*c^2/((1-c^2)*(M+m)))*eps := by
    have ha : 1-c^2 ≠ 0 := ne_of_gt (by nlinarith : 0 < 1-c^2)
    field_simp [ha, ne_of_gt hsum]; ring
  linarith [hres]

/-- The source input spectral cutoff of the pinched two-block reference is
exactly the block of its individual spectral cutoffs. The equality includes
zero-dimensional low subspaces and eigenvalues at the cutoff. -/
theorem reference_lowProjection_blocks
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (eps : ℝ) :
    C149.SpectralGap.lowSpectralProjection
      (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian eps =
    C149.PhysicalHS.reference
      (C149.SpectralGap.lowSpectralProjection hA.isHermitian eps)
      (C149.SpectralGap.lowSpectralProjection hB.isHermitian eps) := by
  let f : ℝ → ℝ := fun x => if x ≤ eps then 1 else 0
  rw [lowProjection_eq_cfc]
  rw [cfc_reference f hA.isHermitian hB.isHermitian]
  rw [← lowProjection_eq_cfc hA.isHermitian eps,
      ← lowProjection_eq_cfc hB.isHermitian eps]

/-- The finite-threshold proof's concrete low-column input projection is the
literal spectral profile projector of the block reference. -/
theorem actual_input_projection_spectral
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (eps : ℝ) :
    C149.ThresholdMass.inputProjection
      (C149.CrossNorm.lowColumns hA.isHermitian eps)
      (C149.CrossNorm.lowColumns hB.isHermitian eps) =
    C149.SpectralGap.lowSpectralProjection
      (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian eps := by
  rw [C149.ThresholdFloor.actual_input_projection_blocks A B hA hB eps,
    reference_lowProjection_blocks A B hA hB eps]


end C149.BlockProfileJoin
