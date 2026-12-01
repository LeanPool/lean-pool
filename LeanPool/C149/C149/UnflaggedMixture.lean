/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.UmegakiHessian
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-! Relative-entropy and Holevo bounds for unflagged mixtures of faithful states. -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Interval
namespace C149.UnflaggedMixture
open C003B C003B.QuantumEntropy C003B.PositiveTrace
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The affine mixture with weight `t` on the first state. -/
def mixture (ρ σ : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (1-t) • σ + t • ρ

/-- The binary entropy of the mixing weight. -/
def binaryEntropy (t : ℝ) : ℝ := -t * Real.log t - (1-t) * Real.log (1-t)

/-- Donald's exact identity in the actual CFC-log Umegaki definition. It is
algebraic and therefore does not require the endpoints to commute. -/
theorem donald_identity (ρ σ : Matrix n n ℂ) (t : ℝ) :
    quantumRelEntropy (mixture ρ σ t) σ =
      t * quantumRelEntropy ρ σ -
        (t * quantumRelEntropy ρ (mixture ρ σ t) +
          (1-t) * quantumRelEntropy σ (mixture ρ σ t)) := by
  simp only [quantumRelEntropy, mixture, add_mul, smul_mul,
    mul_sub, rTr_add, rTr_sub, rTr_real_smul]
  ring

omit [Fintype n] [DecidableEq n] in
lemma mixture_posDef (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : (mixture ρ σ t).PosDef := by
  by_cases hz : t = 0
  · simpa [mixture,hz] using hσ
  · exact Matrix.PosDef.posSemidef_add
      (hσ.posSemidef.smul (sub_nonneg.mpr ht1))
      (hρ.smul (lt_of_le_of_ne ht (Ne.symm hz)))

omit [DecidableEq n] in
lemma mixture_trace_one (ρ σ : Matrix n n ℂ)
    (hρ : Matrix.trace ρ = 1) (hσ : Matrix.trace σ = 1) (t : ℝ) :
    Matrix.trace (mixture ρ σ t) = 1 := by
  simp [mixture,Matrix.trace_add,Matrix.trace_smul,hρ,hσ,Complex.real_smul]

omit [DecidableEq n] in
lemma mixture_faithfulDensity (ρ σ : Matrix n n ℂ)
    (hρ : IsFaithfulDensity ρ) (hσ : IsFaithfulDensity σ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : IsFaithfulDensity (mixture ρ σ t) :=
  ⟨mixture_posDef ρ σ hρ.1 hσ.1 ht ht1, mixture_trace_one ρ σ hρ.2 hσ.2 t⟩

open C003B.ArithmeticResolvent C003B.UmegakiHessian

omit [DecidableEq n] in
lemma schur_trace_nonneg (q : n → n → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    0 ≤ rTr (X * schur q X) := by
  simp only [rTr, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  rw [show X i j = star (X j i) from (hX.apply i j).symm]
  simp only [schur, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [sq_nonneg (X j i).re, sq_nonneg (X j i).im,
    mul_nonneg (hq j i) (sq_nonneg (X j i).re),
    mul_nonneg (hq j i) (sq_nonneg (X j i).im)]

lemma faithfulDividedLog_trace_nonneg (R : Matrix n n ℂ) (hR : R.PosDef)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    0 ≤ rTr (X * faithfulDividedLog R hR X) := by
  let U := hR.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let Y := φ.symm X
  have hY : Y.IsHermitian := (hX.isSelfAdjoint.map φ.symm).isHermitian
  have he : X * faithfulDividedLog R hR X =
      φ (Y * schur (fun i j => dividedLog (hR.isHermitian.eigenvalues i)
        (hR.isHermitian.eigenvalues j)) Y) := by
    rw [map_mul, StarAlgEquiv.apply_symm_apply]
    rfl
  rw [he]
  change 0 ≤ rTr (Unitary.conjStarAlgAut ℂ _ U _)
  rw [rTr_unitary_conjugate]
  exact schur_trace_nonneg _ (fun i j =>
    (dividedLog_pos (hR.eigenvalues_pos i) (hR.eigenvalues_pos j)).le) Y hY

lemma quantumRelEntropy_nonneg (ρ σ : Matrix n n ℂ)
    (hρ : IsFaithfulDensity ρ) (hσ : IsFaithfulDensity σ) :
    0 ≤ quantumRelEntropy ρ σ := by
  rw [quantumRelEntropy_eq_faithful_integral σ ρ hσ.1 hρ.1 (hσ.2.trans hρ.2.symm)]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro s hs
  rw [dite_eq_left hs]
  exact mul_nonneg (sub_nonneg.mpr hs.2)
    (faithfulDividedLog_trace_nonneg _ _ _ (hρ.1.isHermitian.sub hσ.1.isHermitian))

lemma quantumRelEntropy_reference_antitone (ρ A B : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (hA : A.PosDef) (_hB : B.PosDef) (hle : A ≤ B) :
    quantumRelEntropy ρ B ≤ quantumRelEntropy ρ A := by
  have hm : matrixLog A ≤ matrixLog B := CFC.log_le_log hle hA.isStrictlyPositive
  have hp := trace_mul_nonneg hρ (Matrix.le_iff.mp hm)
  simp only [mul_sub, rTr_sub] at hp
  simp only [quantumRelEntropy, mul_sub, rTr_sub]
  linarith

lemma quantumRelEntropy_scaled_self (ρ : Matrix n n ℂ)
    (hρ : IsFaithfulDensity ρ) (t : ℝ) (ht : 0 < t) :
    quantumRelEntropy ρ (t • ρ) = -Real.log t := by
  have hl : matrixLog (t • ρ) = (Real.log t) • (1 : Matrix n n ℂ) + matrixLog ρ := by
    simpa only [matrixLog, CFC.log, Algebra.algebraMap_eq_smul_one] using
      CFC.log_smul' ρ ht hρ.1.isStrictlyPositive
  rw [quantumRelEntropy, hl,
    show matrixLog ρ - ((Real.log t) • (1 : Matrix n n ℂ) + matrixLog ρ) =
      (-Real.log t) • (1 : Matrix n n ℂ) by module,
    mul_smul_comm, mul_one, rTr_real_smul]
  simp [rTr,hρ.2]

lemma quantumRelEntropy_mixture_le_neg_log (ρ σ : Matrix n n ℂ)
    (hρ : IsFaithfulDensity ρ) (hσ : IsFaithfulDensity σ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    quantumRelEntropy ρ (mixture ρ σ t) ≤ -Real.log t := by
  have hle : t • ρ ≤ mixture ρ σ t := by
    change (mixture ρ σ t - t • ρ).PosSemidef
    simpa only [mixture, add_sub_cancel_right] using
      hσ.1.posSemidef.smul (sub_nonneg.mpr ht1)
  have hm := quantumRelEntropy_reference_antitone ρ (t • ρ) (mixture ρ σ t)
    hρ.1.posSemidef (hρ.1.smul ht) (mixture_posDef ρ σ hρ.1 hσ.1 ht.le ht1) hle
  rw [quantumRelEntropy_scaled_self ρ hρ t ht] at hm
  exact hm

omit [Fintype n] [DecidableEq n] in
lemma mixture_swap (ρ σ : Matrix n n ℂ) (t : ℝ) :
    mixture σ ρ (1-t) = mixture ρ σ t := by
  simp only [mixture, sub_sub_cancel]
  exact add_comm _ _

/-- The actual Holevo term for an unflagged mixture lies in the binary entropy
interval, for arbitrary faithful density endpoints. -/
theorem holevo_bounds (ρ σ : Matrix n n ℂ)
    (hρ : IsFaithfulDensity ρ) (hσ : IsFaithfulDensity σ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ t * quantumRelEntropy ρ (mixture ρ σ t) +
      (1-t) * quantumRelEntropy σ (mixture ρ σ t) ∧
    t * quantumRelEntropy ρ (mixture ρ σ t) +
      (1-t) * quantumRelEntropy σ (mixture ρ σ t) ≤ binaryEntropy t := by
  have hmix := mixture_faithfulDensity ρ σ hρ hσ ht ht1
  refine ⟨add_nonneg
    (mul_nonneg ht (quantumRelEntropy_nonneg ρ _ hρ hmix))
    (mul_nonneg (sub_nonneg.mpr ht1) (quantumRelEntropy_nonneg σ _ hσ hmix)), ?_⟩
  by_cases ht0 : t = 0
  · subst t
    simp [mixture, quantumRelEntropy, binaryEntropy, rTr]
  by_cases htone : t = 1
  · subst t
    simp [mixture, quantumRelEntropy, binaryEntropy, rTr]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have htlt : t < 1 := lt_of_le_of_ne ht1 htone
  have hρcap := quantumRelEntropy_mixture_le_neg_log ρ σ hρ hσ htpos ht1
  have hσcap := quantumRelEntropy_mixture_le_neg_log σ ρ hσ hρ
    (sub_pos.mpr htlt) (by linarith : 1-t ≤ 1)
  rw [mixture_swap] at hσcap
  have h1 := mul_le_mul_of_nonneg_left hρcap ht
  have h2 := mul_le_mul_of_nonneg_left hσcap (sub_nonneg.mpr ht1)
  unfold binaryEntropy
  nlinarith

/-- Unflagged finite-dimensional Umegaki mixing, with the source orientation
rho_t=(1-t)sigma+t rho, trace-one and faithfulness hypotheses retained. -/
theorem quantumRelEntropy_mixture_bounds (ρ σ : Matrix n n ℂ)
    (hρ : IsFaithfulDensity ρ) (hσ : IsFaithfulDensity σ)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t * quantumRelEntropy ρ σ - binaryEntropy t ≤
      quantumRelEntropy (mixture ρ σ t) σ ∧
    quantumRelEntropy (mixture ρ σ t) σ ≤ t * quantumRelEntropy ρ σ := by
  have h := holevo_bounds ρ σ hρ hσ ht ht1
  rw [donald_identity]
  constructor <;> linarith

end C149.UnflaggedMixture
