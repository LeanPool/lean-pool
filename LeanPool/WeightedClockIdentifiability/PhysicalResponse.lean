/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# CXS61-06n LEAN1: actual stationary response to determinant pencils

This file proves a conditional algebraic physical-response bridge, not the
all-positive network theorem in DRE8 or DRE9. The input occupation vectors are
solutions of the actual stationary equations and sum to one. They are not
defined by or assumed to satisfy the desired determinant response equation.

The baseline/controlled normalization matrices and the baseline killed block
are required to have nonzero determinant. Establishing those facts from
positive connected-network rates is outside this file.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace CXS61.PhysicalResponse

variable {K : Type*} [Field K]
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Replace the sensor row (vertex zero) by normalization. -/
def normalized (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
  L.updateRow 0 (fun _ => 1)

/-- The actual killed block obtained by deleting sensor row and column. -/
def killed (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
  L.submatrix Fin.succ Fin.succ

/-- The sensor row is zeroed so normalized-system updates preserve that row. -/
def zeroRootRow (U : Matrix (Fin (n + 1)) E K) :=
  U.updateRow 0 (fun _ => 0)

/-- Deleting the sensor row of the edge incidence matrix. -/
def hiddenRows (U : Matrix (Fin (n + 1)) E K) :=
  U.submatrix Fin.succ id

/-- Deleting the sensor column of the edge rate matrix `Vᵀ`. -/
def hiddenCols (Vt : Matrix E (Fin (n + 1)) K) :=
  Vt.submatrix id Fin.succ

/-- The edge multiplier acts on both directions through one diagonal. -/
def generatorAt (U : Matrix (Fin (n + 1)) E K)
    (Vt : Matrix E (Fin (n + 1)) K) (b : E → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  U * diagonal b * Vt

/-- The actual normalized occupation equations, in column-generator convention. -/
def IsNormalizedStationary (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (π : Fin (n + 1) → K) : Prop :=
  L *ᵥ π = 0 ∧ (∑ i, π i) = 1

/-- Source convention `u_e = e_dst - e_src`, with the sensor at vertex zero. -/
def edgeIncidence (src dst : E → Fin (n + 1)) : Matrix (Fin (n + 1)) E K :=
  fun i e => (if i = dst e then 1 else 0) - (if i = src e then 1 else 0)

/-- Source convention `v_eᵀ = -k_src,dst e_srcᵀ + k_dst,src e_dstᵀ`. -/
def edgeRateTranspose (src dst : E → Fin (n + 1)) (forward reverse : E → K) :
    Matrix E (Fin (n + 1)) K :=
  fun e i => -forward e * (if i = src e then 1 else 0) +
    reverse e * (if i = dst e then 1 else 0)

/-- The actual column-generator negative `L=-Q` for the supplied edge rates. -/
def rateGenerator (src dst : E → Fin (n + 1)) (forward reverse : E → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  edgeIncidence src dst * edgeRateTranspose src dst forward reverse

omit [Fintype E] [DecidableEq E] in
lemma incidence_column_sum (src dst : E → Fin (n + 1)) (e : E) :
    (∑ i, edgeIncidence (K := K) src dst i e) = 0 := by
  simp [edgeIncidence, Finset.sum_sub_distrib]

omit [DecidableEq E] in
/-- These edge factors have the required column-sum-zero generator convention. -/
lemma rateGenerator_column_sum (src dst : E → Fin (n + 1))
    (forward reverse : E → K) (j : Fin (n + 1)) :
    (∑ i, rateGenerator src dst forward reverse i j) = 0 := by
  change (∑ i, ∑ e, edgeIncidence src dst i e *
    edgeRateTranspose src dst forward reverse e j) = 0
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, incidence_column_sum, zero_mul, Finset.sum_const_zero]

/-- A physical edge barrier in `generatorAt` multiplies both directional rates. -/
lemma symmetric_rate_barrier (src dst : E → Fin (n + 1))
    (forward reverse b : E → K) :
    generatorAt (edgeIncidence src dst) (edgeRateTranspose src dst forward reverse) b =
      rateGenerator src dst (fun e => b e * forward e) (fun e => b e * reverse e) := by
  simp only [generatorAt, rateGenerator, Matrix.mul_assoc]
  congr 1
  ext e i
  simp only [Matrix.diagonal_mul, edgeRateTranspose]
  ring

lemma normalized_mulVec (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (π : Fin (n + 1) → K) (hπ : IsNormalizedStationary L π) :
    normalized L *ᵥ π = Pi.single 0 1 := by
  ext i
  by_cases hi : i = 0
  · subst i
    simpa [normalized, Matrix.mulVec, dotProduct] using hπ.2
  · simpa [normalized, Matrix.mulVec, dotProduct, hi, Ne.symm hi] using
      congrFun hπ.1 i

/-- The root Cramer numerator is exactly the actual killed-block determinant. -/
lemma root_cramer_numerator
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    ((normalized L).updateCol 0 (Pi.single 0 1)).det = (killed L).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [normalized, killed, Matrix.submatrix, Fin.succ_ne_zero]

/-- Derives the root occupation from stationarity plus actual normalization. -/
theorem stationary_root_eq_det_ratio
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (π : Fin (n + 1) → K) (hπ : IsNormalizedStationary L π)
    (hM : (normalized L).det ≠ 0) :
    π 0 = (killed L).det / (normalized L).det := by
  have hu : IsUnit (normalized L).det := isUnit_iff_ne_zero.mpr hM
  have hsolve : (normalized L)⁻¹ *ᵥ Pi.single 0 1 = π := by
    rw [← normalized_mulVec L π hπ, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have hc := congrFun ((normalized L).det_smul_inv_mulVec_eq_cramer
    (Pi.single 0 1) hu) 0
  rw [hsolve, Matrix.cramer_apply, root_cramer_numerator] at hc
  have hc' : (normalized L).det * π 0 = (killed L).det := hc
  apply (eq_div_iff hM).mpr
  simpa [mul_comm] using hc'

lemma generatorAt_one (U : Matrix (Fin (n + 1)) E K)
    (Vt : Matrix E (Fin (n + 1)) K) :
    generatorAt U Vt (fun _ => 1) = U * Vt := by
  simp [generatorAt]

lemma generatorAt_update (U : Matrix (Fin (n + 1)) E K)
    (Vt : Matrix E (Fin (n + 1)) K) (b : E → K) :
    generatorAt U Vt b = U * Vt + U * diagonal (fun e => b e - 1) * Vt := by
  have hd : diagonal (fun e => b e - 1) = diagonal b - 1 := by
    simpa using (Matrix.diagonal_sub b (fun _ => 1)).symm
  rw [generatorAt, hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  abel

omit [DecidableEq E] in
lemma normalized_update (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (U : Matrix (Fin (n + 1)) E K) (Vt : Matrix E (Fin (n + 1)) K)
    (D : Matrix E E K) :
    normalized (L + U * D * Vt) = normalized L + zeroRootRow U * D * Vt := by
  ext i j
  by_cases hi : i = 0
  · subst i
    simp [normalized, zeroRootRow, Matrix.mul_apply]
  · simp [normalized, zeroRootRow, Matrix.mul_apply, hi]

omit [DecidableEq E] in
lemma killed_update (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (U : Matrix (Fin (n + 1)) E K) (Vt : Matrix E (Fin (n + 1)) K)
    (D : Matrix E E K) :
    killed (L + U * D * Vt) = killed L + hiddenRows U * D * hiddenCols Vt := by
  ext i j
  simp [killed, hiddenRows, hiddenCols, Matrix.mul_apply]

/-- General rectangular determinant lemma with the control diagonal placed first. -/
lemma det_barrier_update {I : Type*} [Fintype I] [DecidableEq I]
    (N : Matrix I I K) (U : Matrix I E K) (Vt : Matrix E I K)
    (D : Matrix E E K) (hN : N.det ≠ 0) :
    (N + U * D * Vt).det = N.det * (1 + D * (Vt * N⁻¹ * U)).det := by
  rw [Matrix.mul_assoc, Matrix.det_add_mul U (D * Vt) (isUnit_iff_ne_zero.mpr hN)]
  congr 1
  simp only [Matrix.mul_assoc]

/-- Actual physical observation-to-determinant bridge, conditional on explicit
nonzero determinants. `θ` is any nonzero fixed dilution, so it cancels. -/
theorem normalized_response_determinants
    (Ufull : Matrix (Fin (n + 1)) E K)
    (Vt : Matrix E (Fin (n + 1)) K) (b : E → K)
    (π₁ πb : Fin (n + 1) → K) (θ : K)
    (hπ₁ : IsNormalizedStationary (Ufull * Vt) π₁)
    (hπb : IsNormalizedStationary (generatorAt Ufull Vt b) πb)
    (hM₁ : (normalized (Ufull * Vt)).det ≠ 0)
    (hMb : (normalized (generatorAt Ufull Vt b)).det ≠ 0)
    (hS₁ : (killed (Ufull * Vt)).det ≠ 0) (hθ : θ ≠ 0) :
    (θ * πb 0) / (θ * π₁ 0) =
      (1 + diagonal (fun e => b e - 1) *
        (hiddenCols Vt * (killed (Ufull * Vt))⁻¹ * hiddenRows Ufull)).det /
      (1 + diagonal (fun e => b e - 1) *
        (Vt * (normalized (Ufull * Vt))⁻¹ * zeroRootRow Ufull)).det := by
  let M := normalized (Ufull * Vt)
  let S := killed (Ufull * Vt)
  let D := diagonal (fun e => b e - 1)
  have hMupdate : (normalized (generatorAt Ufull Vt b)).det =
      M.det * (1 + D * (Vt * M⁻¹ * zeroRootRow Ufull)).det := by
    rw [generatorAt_update, normalized_update]
    exact det_barrier_update M (zeroRootRow Ufull) Vt D hM₁
  have hSupdate : (killed (generatorAt Ufull Vt b)).det =
      S.det * (1 + D * (hiddenCols Vt * S⁻¹ * hiddenRows Ufull)).det := by
    rw [generatorAt_update, killed_update]
    exact det_barrier_update S (hiddenRows Ufull) (hiddenCols Vt) D hS₁
  have hden : (1 + D * (Vt * M⁻¹ * zeroRootRow Ufull)).det ≠ 0 := by
    intro hz
    apply hMb
    rw [hMupdate, hz, mul_zero]
  rw [stationary_root_eq_det_ratio _ πb hπb hMb,
    stationary_root_eq_det_ratio _ π₁ hπ₁ hM₁, hMupdate, hSupdate]
  change (θ * (S.det * _ / (M.det * _))) / (θ * (S.det / M.det)) =
    (1 + D * (hiddenCols Vt * S⁻¹ * hiddenRows Ufull)).det /
    (1 + D * (Vt * M⁻¹ * zeroRootRow Ufull)).det
  field_simp [hθ, hden, show M.det ≠ 0 from hM₁, show S.det ≠ 0 from hS₁]

/-- Concrete edge-rate specialization. Occupations solve the generator before
and after both directions of each edge are multiplied by `b_e`. Endpoint/rate
positivity can be supplied by a physical application; the determinant
nonvanishing obligations remain explicit rather than being inferred here. -/
theorem edge_rate_response_determinants
    (src dst : E → Fin (n + 1)) (forward reverse b : E → K)
    (π₁ πb : Fin (n + 1) → K) (θ : K)
    (hπ₁ : IsNormalizedStationary (rateGenerator src dst forward reverse) π₁)
    (hπb : IsNormalizedStationary
      (rateGenerator src dst (fun e => b e * forward e) (fun e => b e * reverse e)) πb)
    (hM₁ : (normalized (rateGenerator src dst forward reverse)).det ≠ 0)
    (hMb : (normalized
      (rateGenerator src dst (fun e => b e * forward e) (fun e => b e * reverse e))).det ≠ 0)
    (hS₁ : (killed (rateGenerator src dst forward reverse)).det ≠ 0) (hθ : θ ≠ 0) :
    (θ * πb 0) / (θ * π₁ 0) =
      (1 + diagonal (fun e => b e - 1) *
        (hiddenCols (edgeRateTranspose src dst forward reverse) *
          (killed (rateGenerator src dst forward reverse))⁻¹ *
          hiddenRows (edgeIncidence src dst))).det /
      (1 + diagonal (fun e => b e - 1) *
        (edgeRateTranspose src dst forward reverse *
          (normalized (rateGenerator src dst forward reverse))⁻¹ *
          zeroRootRow (edgeIncidence src dst))).det := by
  apply normalized_response_determinants
    (edgeIncidence src dst) (edgeRateTranspose src dst forward reverse) b π₁ πb θ hπ₁
  · simpa only [symmetric_rate_barrier] using hπb
  · exact hM₁
  · simpa only [symmetric_rate_barrier] using hMb
  · exact hS₁
  · exact hθ

end CXS61.PhysicalResponse
