/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.SupportedSchurGraph
public import Mathlib.Topology.Instances.Matrix

/-!
# Schur leakage coefficients and the small-coupling ratio
-/

@[expose] public section

noncomputable section
open Matrix Unitary Filter
open scoped ComplexOrder MatrixOrder Topology
namespace C149.SchurGraph
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma trace_pos_of_posSemidef_ne_zero {B : Matrix n n ℂ} (hB : B.PosSemidef) (hB0 : B ≠ 0) :
    0 < (trace B).re := by
  have hn := Complex.nonneg_iff.mp hB.trace_nonneg
  have he : (trace B).re ≠ 0 := by
    intro he
    apply hB0
    apply hB.trace_eq_zero_iff.mp
    exact Complex.ext he hn.2.symm
  exact lt_of_le_of_ne hn.1 (Ne.symm he)

omit [DecidableEq n] in
/-- Strict trace pairing with a faithful positive matrix, proved on actual matrices. -/
lemma trace_pairing_pos {B D : Matrix n n ℂ} (hB : B.PosSemidef) (hB0 : B ≠ 0)
    (hD : D.PosDef) : 0 < (trace (B*D)).re := by
  classical
  obtain ⟨Y, hY, hDform⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hD.isStrictlyPositive
  have hP := hB.mul_mul_conjTranspose_same Y
  have hP0 : Y * B * Yᴴ ≠ 0 := by
    intro he
    let := hY.invertible
    have hYstar : IsUnit Yᴴ := by simpa only [star_eq_conjTranspose] using hY.star
    let := hYstar.invertible
    apply hB0
    have hz : Y*B = Y*0 := by
      apply (Matrix.mul_left_inj_of_invertible (A := Yᴴ)).mp
      simpa using he
    exact (Matrix.mul_right_inj_of_invertible (A := Y)).mp hz
  have hp := trace_pos_of_posSemidef_ne_zero hP hP0
  have ht : trace (Y*B*Yᴴ) = trace (B*D) := by
    rw [trace_mul_cycle, hDform, star_eq_conjTranspose, trace_mul_comm]
  rwa [ht] at hp

omit [DecidableEq m] [Fintype n] in
lemma continuous_H (A : Matrix m n ℂ) : Continuous (H A) := by
  unfold H
  fun_prop

omit [DecidableEq m] in
lemma continuous_M (A : Matrix m n ℂ) : Continuous (M A) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  have hdet : (H A h).det ≠ 0 :=
    ((H A h).isUnit_iff_isUnit_det.mp (H_posDef A h).isUnit).ne_zero
  have hinv := continuousAt_matrix_inv (H A h)
    (by simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hdet))
  exact hinv.comp (continuous_H A).continuousAt

/-- Real trace of the compressed operator against the inverse normal Gram matrix. -/
def leakageCoefficient (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) : ℝ :=
  (trace (C F A * M A h)).re

/-- Real trace of the block-diagonal graph operator against its normal projection. -/
def leakage (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) : ℝ :=
  (trace (R F A h * Q A h)).re

omit [DecidableEq m] in
lemma coefficient_continuous (F : Matrix m m ℂ) (A : Matrix m n ℂ) :
    Continuous (leakageCoefficient F A) := by
  exact Complex.continuous_re.comp ((continuous_const.mul (continuous_M A)).matrix_trace)

omit [DecidableEq m] in
lemma M_zero (A : Matrix m n ℂ) : M A 0 = 1 := by simp [M, H]

omit [DecidableEq m] in
lemma coefficient_zero (F : Matrix m m ℂ) (A : Matrix m n ℂ) :
    leakageCoefficient F A 0 = (trace (C F A)).re := by
  simp [leakageCoefficient, M_zero]

omit [DecidableEq m] in
lemma coefficient_tendsto (F : Matrix m m ℂ) (A : Matrix m n ℂ) :
    Tendsto (leakageCoefficient F A) (𝓝 0) (𝓝 (trace (C F A)).re) := by
  simpa only [coefficient_zero] using (coefficient_continuous F A).continuousAt.tendsto (x := 0)

omit [DecidableEq m] in
lemma leakage_eq (F : Matrix m m ℂ) (A : Matrix m n ℂ) (h : ℝ) :
    leakage F A h = 2*h^2*leakageCoefficient F A h := by
  simp only [leakage, exact_leakage, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, leakageCoefficient]

omit [DecidableEq m] in
lemma coefficient_pos {F : Matrix m m ℂ} (hF : F.PosSemidef)
    (A : Matrix m n ℂ) (h : ℝ) (hC : C F A ≠ 0) : 0 < leakageCoefficient F A h :=
  trace_pairing_pos (C_posSemidef hF A) hC (M_posDef A h)

omit [DecidableEq m] in
lemma leakage_pos {F : Matrix m m ℂ} (hF : F.PosSemidef)
    (A : Matrix m n ℂ) (h : ℝ) (hh : h ≠ 0) (hC : C F A ≠ 0) : 0 < leakage F A h := by
  rw [leakage_eq]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hh)) (coefficient_pos hF A h hC)

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma C_eq_zero_iff_signal_eq_zero {F : Matrix m m ℂ} (hF : F.PosSemidef)
    (A : Matrix m n ℂ) : C F A = 0 ↔ F*A = 0 := by
  constructor
  · intro hc
    rw [C, Matrix.mul_assoc] at hc
    ext i j
    have hj : star (A.col j) ⬝ᵥ (F *ᵥ A.col j) = 0 := by
      have hd := congrArg (fun B : Matrix n n ℂ => B j j) hc
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.col, Matrix.conjTranspose_apply] using hd
    have hz := hF.dotProduct_mulVec_zero_iff.mp hj
    exact congrFun hz i
  · intro hc
    simp [C, Matrix.mul_assoc, hc]

omit [Fintype n] [DecidableEq n] in
lemma source_schur_nonzero {F : Matrix m m ℂ} (hF : F.PosSemidef)
    (T : Matrix m n ℂ) (hT : K hF.isHermitian * T = 0) (hT0 : T ≠ 0) :
    C F (pinv hF.isHermitian * T) ≠ 0 := by
  intro hc
  have hz := (C_eq_zero_iff_signal_eq_zero hF _).mp hc
  rw [pinv_slope_recovers hF.isHermitian T hT] at hz
  exact hT0 hz

lemma source_leakage_pos {F : Matrix m m ℂ} (hF : F.PosSemidef)
    (T : Matrix m n ℂ) (hT : K hF.isHermitian * T = 0) (hT0 : T ≠ 0)
    (h : ℝ) (hh : h ≠ 0) :
    0 < (trace (R F (pinv hF.isHermitian*T) h *
      supportedQ hF.isHermitian (pinv hF.isHermitian*T) h)).re := by
  have he := leakage_pos hF (pinv hF.isHermitian*T) h hh (source_schur_nonzero hF T hT hT0)
  simpa only [leakage, supported_exact_leakage, exact_leakage] using he

variable {m₂ n₂ : Type*} [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]

omit [DecidableEq m] [DecidableEq m₂] in
/-- Trace preservation and exact Schur completion imply the coefficient ratio tends to one. -/
theorem coefficient_ratio_tendsto (F : Matrix m m ℂ) (A : Matrix m n ℂ)
    (F₂ : Matrix m₂ m₂ ℂ) (A₂ : Matrix m₂ n₂ ℂ)
    (ht : (trace (C F₂ A₂)).re = (trace (C F A)).re)
    (hv : (trace (C F A)).re ≠ 0) :
    Tendsto (fun h : ℝ => leakageCoefficient F₂ A₂ h / leakageCoefficient F A h)
      (𝓝 0) (𝓝 1) := by
  have he := (coefficient_tendsto F₂ A₂).div (coefficient_tendsto F A) hv
  have hf : (leakageCoefficient F₂ A₂ / leakageCoefficient F A) =
      (fun h : ℝ => leakageCoefficient F₂ A₂ h / leakageCoefficient F A h) := rfl
  rw [hf, ht, div_self hv] at he
  exact he

omit [DecidableEq m] [DecidableEq m₂] in
/-- Actual unnormalized input/output leakage ratio, along positive h, tends to one. -/
theorem leakage_ratio_tendsto (F : Matrix m m ℂ) (A : Matrix m n ℂ)
    (F₂ : Matrix m₂ m₂ ℂ) (A₂ : Matrix m₂ n₂ ℂ)
    (ht : (trace (C F₂ A₂)).re = (trace (C F A)).re)
    (hv : (trace (C F A)).re ≠ 0) :
    Tendsto (fun h : ℝ => leakage F₂ A₂ h / leakage F A h)
      (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
  have hlim : Tendsto (fun h : ℝ => leakageCoefficient F₂ A₂ h / leakageCoefficient F A h)
      (𝓝[Set.Ioi 0] 0) (𝓝 1) :=
    (coefficient_ratio_tendsto F A F₂ A₂ ht hv).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : 2*h^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt hh))
  rw [leakage_eq, leakage_eq]
  exact (mul_div_mul_left _ _ hn).symm


end C149.SchurGraph
