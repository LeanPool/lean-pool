/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.DRE43TraceScalar
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Trace and positive functional estimates for the finite-dimensional DRE43 bound. -/

@[expose] public section

open scoped BigOperators MatrixOrder ComplexOrder

namespace C149.DRE43TraceAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact first identity of DRE43 Lemma 43.2, over complex matrices.
No projection restriction is needed for this algebraic identity. -/
theorem trace_complement_identity (T D P : Matrix n n ℂ) (hTD : Commute T D) :
    (T * D).trace - (T * P * D * P).trace =
      2 * (T * D * (1 - P)).trace - (T * (1 - P) * D * (1 - P)).trace := by
  have hc : (T * P * D).trace = (T * D * P).trace := by
    rw [Matrix.trace_mul_cycle, hTD.eq.symm]
  simp only [mul_sub, sub_mul, mul_one, Matrix.trace_sub]
  rw [hc]
  ring

/-- A positive-semidefinite chord certificate for complex commuting matrices.
It eliminates any need to choose a common eigenbasis of T and D at this step.
The scalar μ is later a compression eigenvalue. -/
theorem matrix_chord_certificate (T D : Matrix n n ℂ) (m M μ d0 : ℝ)
    (hm : 0 ≤ m) (hmM : m ≤ M) (hμ : 2 * m ≤ μ) (hμM : μ ≤ M)
    (hTD : Commute T D)
    (hlo : 0 ≤ T - m • (1 : Matrix n n ℂ))
    (hhi : 0 ≤ M • (1 : Matrix n n ℂ) - T)
    (hD : 0 ≤ D) (hDhi : 0 ≤ d0 • (1 : Matrix n n ℂ) - D) :
    0 ≤ (M - m) • (((2 : ℝ) • T - μ • (1 : Matrix n n ℂ)) * D) +
      (d0 * (μ - 2 * m)) • (M • (1 : Matrix n n ℂ) - T) := by
  have hc1 : Commute (T - m • (1 : Matrix n n ℂ)) D :=
    hTD.sub_left ((Commute.one_left D).smul_left m)
  have hc2D : Commute (M • (1 : Matrix n n ℂ) - T) D :=
    ((Commute.one_left D).smul_left M).sub_left hTD
  have hc2 : Commute (M • (1 : Matrix n n ℂ) - T)
      (d0 • (1 : Matrix n n ℂ) - D) :=
    ((Commute.one_right _).smul_right d0).sub_right hc2D
  have hpos1 := hc1.mul_nonneg hlo hD
  have hpos2 := hc2.mul_nonneg hhi hDhi
  have hp : 0 ≤ (2 * M - μ) • ((T - m • (1 : Matrix n n ℂ)) * D) +
      (μ - 2 * m) • ((M • (1 : Matrix n n ℂ) - T) *
        (d0 • (1 : Matrix n n ℂ) - D)) :=
    add_nonneg (smul_nonneg (by linarith : 0 ≤ 2 * M - μ) hpos1)
      (smul_nonneg (by linarith : 0 ≤ μ - 2 * m) hpos2)
  convert hp using 1
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_sub, smul_smul]
  module

/-- The central compression-vector bound for every normalized positive real
linear functional on complex matrices. A unit-vector expectation is an instance. -/
theorem positive_functional_loss_normalized (T D : Matrix n n ℂ)
    (φ : Matrix n n ℂ →ₗ[ℝ] ℝ) (K d0 : ℝ)
    (hφ : ∀ A, 0 ≤ A → 0 ≤ φ A) (hφ1 : φ 1 = 1)
    (hK : 1 ≤ K) (hd0 : 0 ≤ d0) (hTD : Commute T D)
    (hlo : 0 ≤ T - (1 : Matrix n n ℂ))
    (hhi : 0 ≤ K • (1 : Matrix n n ℂ) - T)
    (hD : 0 ≤ D) (hDhi : 0 ≤ d0 • (1 : Matrix n n ℂ) - D) :
    -(C149.DRE43TraceScalar.chi K * d0 * φ T) ≤
      2 * φ (T * D) - φ T * φ D := by
  have hμlo : 1 ≤ φ T := by
    have h := hφ _ hlo
    simpa [map_sub, hφ1] using h
  have hμhi : φ T ≤ K := by
    have h := hφ _ hhi
    simpa [map_sub, map_smul, hφ1, smul_eq_mul] using h
  have hchi := C149.DRE43TraceScalar.chi_nonneg hK
  have hbase : 0 ≤ C149.DRE43TraceScalar.chi K * d0 * φ T :=
    mul_nonneg (mul_nonneg hchi hd0) (by linarith)
  by_cases hμ2 : φ T ≤ 2
  · have hp : 0 ≤ (2 : ℝ) • T - φ T • (1 : Matrix n n ℂ) := by
      have h := add_nonneg (smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlo)
        (smul_nonneg (by linarith : 0 ≤ 2 - φ T) (show (0 : Matrix n n ℂ) ≤ 1 from zero_le_one))
      convert h using 1
      module
    have hc : Commute ((2 : ℝ) • T - φ T • (1 : Matrix n n ℂ)) D :=
      (hTD.smul_left (2 : ℝ)).sub_left ((Commute.one_left D).smul_left (φ T))
    have h := hφ _ (hc.mul_nonneg hp hD)
    simp only [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul] at h
    linarith
  · have hK' : 1 < K := by linarith
    have hcert := matrix_chord_certificate T D 1 K (φ T) d0 (by norm_num) hK
      (by linarith) hμhi hTD (by simpa using hlo) hhi hD hDhi
    have h := hφ _ hcert
    simp only [map_add, map_sub, map_smul, sub_mul, smul_mul_assoc, one_mul,
      smul_eq_mul, hφ1, mul_one] at h
    have hs := C149.DRE43TraceScalar.sharp_chord_ratio hK' (by linarith : 0 ≤ φ T) hμhi
    rw [max_eq_left (by linarith : 0 ≤ φ T - 2), div_mul_eq_mul_div] at hs
    have hs' := (div_le_iff₀ (by linarith : 0 < K - 1)).mp hs
    have hs'' := mul_le_mul_of_nonneg_left hs' hd0
    nlinarith

/-- Exact m > 0 version of the central matrix moment estimate. -/
theorem positive_functional_loss (T D : Matrix n n ℂ)
    (φ : Matrix n n ℂ →ₗ[ℝ] ℝ) (m M d0 : ℝ)
    (hφ : ∀ A, 0 ≤ A → 0 ≤ φ A) (hφ1 : φ 1 = 1)
    (hm : 0 < m) (hd0 : 0 ≤ d0) (hTD : Commute T D)
    (hlo : 0 ≤ T - m • (1 : Matrix n n ℂ))
    (hhi : 0 ≤ M • (1 : Matrix n n ℂ) - T)
    (hD : 0 ≤ D) (hDhi : 0 ≤ d0 • (1 : Matrix n n ℂ) - D) :
    -(C149.DRE43TraceScalar.chi (M / m) * d0 * φ T) ≤
      2 * φ (T * D) - φ T * φ D := by
  have hμlo : m ≤ φ T := by
    have h := hφ _ hlo
    simpa [map_sub, map_smul, hφ1, smul_eq_mul] using h
  have hμhi : φ T ≤ M := by
    have h := hφ _ hhi
    simpa [map_sub, map_smul, hφ1, smul_eq_mul] using h
  have hmM : m ≤ M := hμlo.trans hμhi
  have hnlo : 0 ≤ m⁻¹ • T - (1 : Matrix n n ℂ) := by
    have h := smul_nonneg (inv_nonneg.mpr hm.le) hlo
    convert h using 1
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hm), one_smul]
  have hnhi : 0 ≤ (M / m) • (1 : Matrix n n ℂ) - m⁻¹ • T := by
    have h := smul_nonneg (inv_nonneg.mpr hm.le) hhi
    convert h using 1
    simp only [smul_sub, smul_smul]
    module
  have hnorm := positive_functional_loss_normalized (m⁻¹ • T) D φ (M / m) d0 hφ hφ1
    ((le_div_iff₀ hm).mpr (by simpa using hmM)) hd0 (hTD.smul_left m⁻¹) hnlo hnhi hD hDhi
  simp only [smul_mul_assoc, map_smul, smul_eq_mul] at hnorm
  have hscaled := mul_le_mul_of_nonneg_left hnorm hm.le
  convert hscaled using 1 <;> field_simp





end C149.DRE43TraceAlgebra
