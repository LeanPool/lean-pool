/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.InverseDualFlags
public import LeanPool.C149.C003B.QuantumEntropy
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-! # Ordered congruence bounds and logarithmic sandwiches -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

namespace C149.OrderedCongruence

open C149.OrderedTriangular C149.InverseDualQR C149.InverseDualFlags
variable {n : ℕ}

lemma norm_sq_le_of_right_gram
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hgram : Lᴴ * L ≤ b • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    ‖L‖ ^ 2 ≤ b := by
  have hh := CStarAlgebra.norm_le_norm_of_le_of_nonneg hgram
    (Matrix.posSemidef_conjTranspose_mul_self L).nonneg
  simpa only [Matrix.l2_opNorm_conjTranspose_mul_self, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hb, norm_one, mul_one, pow_two] using hh

lemma left_gram_le_of_right_gram
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hgram : Lᴴ * L ≤ b • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    L * Lᴴ ≤ b • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hnorm := norm_sq_le_of_right_gram L b hb hgram
  have hbase : L * Lᴴ ≤ ‖L‖ ^ 2 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    simpa only [star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one] using
      CStarAlgebra.mul_star_le_algebraMap_norm_sq L
  exact hbase.trans (smul_le_smul_of_nonneg_right hnorm Matrix.PosSemidef.one.nonneg)

/-- Exact scalar Gram constants transfer to the weighted triangular
congruence; no singular-value equality is assumed. -/
theorem lower_sandwich_of_right_gram
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hL : L.IsLowerTriangular) (hunit : IsUnit L)
    (alpha beta : ℝ) (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hlo : alpha • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ≤ Lᴴ * L)
    (hhi : Lᴴ * L ≤ beta • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    alpha • Matrix.diagonal (fun i => (lam i : ℂ)) ≤
      L * Matrix.diagonal (fun i => (lam i : ℂ)) * Lᴴ ∧
    L * Matrix.diagonal (fun i => (lam i : ℂ)) * Lᴴ ≤
      beta • Matrix.diagonal (fun i => (lam i : ℂ)) := by
  let _ : Invertible L := hunit.invertible
  have hi : L * L⁻¹ = 1 := Matrix.mul_inv_of_invertible L
  have his : (L⁻¹)ᴴ * Lᴴ = 1 := by rw [← conjTranspose_mul, hi, conjTranspose_one]
  have hprod : (L⁻¹)ᴴ * (Lᴴ * L) * L⁻¹ = 1 := by
    calc
      _ = ((L⁻¹)ᴴ * Lᴴ) * (L * L⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [his, hi, Matrix.one_mul]
  have higr : (L⁻¹)ᴴ * L⁻¹ ≤ alpha⁻¹ •
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    have hh := congruence_mono hlo (L⁻¹)ᴴ
    simp only [conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hh
    rw [hprod] at hh
    have hh' := smul_le_smul_of_nonneg_left hh (inv_pos.mpr halpha).le
    simpa only [smul_smul, inv_mul_cancel₀ halpha.ne', one_smul] using hh'
  have hLi : L⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  have hli := lower_congruence_le_of_gram lam hlam hmono L⁻¹ hLi alpha⁻¹
    (left_gram_le_of_right_gram L⁻¹ alpha⁻¹ (inv_pos.mpr halpha).le higr)
  have hh := congruence_mono hli L
  have heq : L * (L⁻¹ * Matrix.diagonal (fun i => (lam i : ℂ)) * (L⁻¹)ᴴ) * Lᴴ =
      Matrix.diagonal (fun i => (lam i : ℂ)) := by
    calc
      _ = (L * L⁻¹) * Matrix.diagonal (fun i => (lam i : ℂ)) * ((L⁻¹)ᴴ * Lᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (lam i : ℂ)) := by rw [hi, his]; simp
  rw [heq] at hh
  have hh' := smul_le_smul_of_nonneg_left hh halpha.le
  constructor
  · simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ halpha.ne', one_smul] using hh'
  · exact lower_congruence_le_of_gram lam hlam hmono L hL beta
      (left_gram_le_of_right_gram L beta hbeta.le hhi)

/-- The complete all-threshold inverse-dual flag, congruence and CFC-log
sandwich. Full QR is constructed from the inverse-adjoint coordinates.
This is DRE26 Lemmas 1–2 and equation (6), with all quantifiers joined. -/
theorem ordered_dual_flags_log_sandwich
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ i, 0 < lam i) (hmono : Monotone lam)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V)
    (alpha beta : ℝ) (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hlo : alpha • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ beta • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      let Λ := Matrix.diagonal (fun i => (lam i : ℂ))
      let T := V * (E : Matrix _ _ ℂ) * Λ * (E : Matrix _ _ ℂ)ᴴ * Vᴴ
      let B := (U : Matrix _ _ ℂ) * Λ * (U : Matrix _ _ ℂ)ᴴ
      let logB := (U : Matrix _ _ ℂ) *
        Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * (U : Matrix _ _ ℂ)ᴴ
      (∀ eps : ℝ,
        C149.SpectralGapConcrete.gramSupportProjection
          ((Vᴴ)⁻¹ * ((E : Matrix _ _ ℂ) * cutoffProjection lam eps * (E : Matrix _ _ ℂ)ᴴ)) =
          (U : Matrix _ _ ℂ) * cutoffProjection lam eps * (U : Matrix _ _ ℂ)ᴴ) ∧
      alpha • B ≤ T ∧ T ≤ beta • B ∧
      logB + Real.log alpha • (1 : Matrix _ _ ℂ) ≤ CFC.log T ∧
      CFC.log T ≤ logB + Real.log beta • (1 : Matrix _ _ ℂ) := by
  let e : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := E
  let A := (Vᴴ)⁻¹ * e
  have hA : IsUnit A :=
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_conjTranspose V).mpr hV)).mul
      Unitary.isUnit_coe
  obtain ⟨U, R, hR, hRunit, hQR⟩ := exists_unitary_upper_isUnit A hA
  let u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U
  let L := (R⁻¹)ᴴ
  let Λ := Matrix.diagonal (fun i => (lam i : ℂ))
  let T := V * e * Λ * eᴴ * Vᴴ
  let B := u * Λ * uᴴ
  let logB := u * Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * uᴴ
  have hU : uᴴ * u = 1 := Unitary.coe_star_mul_self U
  have hU' : u * uᴴ = 1 := Unitary.coe_mul_star_self U
  have hE : eᴴ * e = 1 := Unitary.coe_star_mul_self E
  have hE' : e * eᴴ = 1 := Unitary.coe_mul_star_self E
  let _ : Invertible R := hRunit.invertible
  have hRRi : R * R⁻¹ = 1 := Matrix.mul_inv_of_invertible R
  have hVV : Vᴴ * (Vᴴ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose V).mpr hV))
  have hVA : Vᴴ * A = e := by
    calc
      _ = (Vᴴ * (Vᴴ)⁻¹) * e := by simp only [A, Matrix.mul_assoc]
      _ = e := by rw [hVV, Matrix.one_mul]
  have hVU : Vᴴ * u = e * R⁻¹ := by
    calc
      Vᴴ * u = Vᴴ * (u * (R * R⁻¹)) := by rw [hRRi]; simp
      _ = (Vᴴ * A) * R⁻¹ := by rw [← hQR]; simp only [u, Matrix.mul_assoc]
      _ = e * R⁻¹ := by rw [hVA]
  have hUsV : uᴴ * V = L * eᴴ := by
    have hh := congrArg Matrix.conjTranspose hVU
    simpa only [L, conjTranspose_mul, conjTranspose_conjTranspose] using hh
  have hVfac : V = u * L * eᴴ := by
    calc
      V = u * (uᴴ * V) := by rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
      _ = u * L * eᴴ := by rw [hUsV, Matrix.mul_assoc]
  have hVe : V * e = u * L := by
    rw [hVfac, Matrix.mul_assoc (u * L) eᴴ e, hE, Matrix.mul_one]
  have hLtri : L.IsLowerTriangular := by
    have hRi : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
    intro i j hij
    have hz : R⁻¹ j i = 0 := hRi (i := j) (j := i) hij
    simp only [L, Matrix.conjTranspose_apply, hz, star_zero]
  have hLunit : IsUnit L :=
    (Matrix.isUnit_conjTranspose _).mpr (Matrix.isUnit_nonsing_inv_iff.mpr hRunit)
  have hgram : eᴴ * (Vᴴ * V) * e = Lᴴ * L := by
    calc
      _ = (V * e)ᴴ * (V * e) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (u * L)ᴴ * (u * L) := by rw [hVe]
      _ = Lᴴ * (uᴴ * u) * L := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Lᴴ * L := by rw [hU, Matrix.mul_one]
  have hloL : alpha • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ≤ Lᴴ * L := by
    have hh := congruence_mono hlo eᴴ
    simp only [conjTranspose_conjTranspose] at hh
    rw [hgram] at hh
    simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hE] using hh
  have hhiL : Lᴴ * L ≤ beta • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    have hh := congruence_mono hhi eᴴ
    simp only [conjTranspose_conjTranspose] at hh
    rw [hgram] at hh
    simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hE] using hh
  have hT : T = u * (L * Λ * Lᴴ) * uᴴ := by
    calc
      T = (V * e) * Λ * (V * e)ᴴ := by simp only [T, conjTranspose_mul, Matrix.mul_assoc]
      _ = (u * L) * Λ * (u * L)ᴴ := by rw [hVe]
      _ = u * (L * Λ * Lᴴ) * uᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨hl, hu⟩ := lower_sandwich_of_right_gram lam (fun i => (hlam i).le) hmono
    L hLtri hLunit alpha beta halpha hbeta hloL hhiL
  have hlB : alpha • B ≤ T := by
    rw [hT]
    simpa only [B, Λ, Matrix.mul_smul, Matrix.smul_mul] using congruence_mono hl u
  have huB : T ≤ beta • B := by
    rw [hT]
    simpa only [B, Λ, Matrix.mul_smul, Matrix.smul_mul] using congruence_mono hu u
  have hΛ : Λ.PosDef := Matrix.PosDef.diagonal (fun i => by exact_mod_cast hlam i)
  have hB : B.PosDef :=
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := U))).mpr hΛ
  have hlogB : CFC.log B = logB := by
    simpa only [CFC.log, B, logB, Λ, u, C003B.QuantumEntropy.matrixLog,
      C003B.QuantumEntropy.spectralState, C003B.QuantumEntropy.realDiagonal,
      Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_apply] using
      C003B.QuantumEntropy.matrixLog_spectralState U lam
  have hlogl := CFC.log_le_log hlB (hB.smul halpha).isStrictlyPositive
  have hlogu := CFC.log_le_log huB ((hB.smul halpha).isStrictlyPositive.of_le hlB)
  rw [CFC.log_smul' B halpha hB.isStrictlyPositive, hlogB,
    Algebra.algebraMap_eq_smul_one] at hlogl
  rw [CFC.log_smul' B hbeta hB.isStrictlyPositive, hlogB,
    Algebra.algebraMap_eq_smul_one] at hlogu
  refine ⟨U, ?_⟩
  change (∀ eps : ℝ, _) ∧ alpha • B ≤ T ∧ T ≤ beta • B ∧
    logB + Real.log alpha • (1 : Matrix _ _ ℂ) ≤ CFC.log T ∧
    CFC.log T ≤ logB + Real.log beta • (1 : Matrix _ _ ℂ)
  refine ⟨?_, hlB, huB, ?_, ?_⟩
  · intro eps
    have hh := qr_cutoff_support lam hmono U E R hR hRunit eps
    rw [hQR] at hh
    simpa only [A, e, Matrix.mul_assoc] using hh
  · simpa only [add_comm] using hlogl
  · simpa only [add_comm] using hlogu


end C149.OrderedCongruence
