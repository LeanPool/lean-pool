/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteWeights
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-! The actual bounded diagonal operators and coefficient-space vectors in
C112 Appendix A.2. The scalar weight estimates come from C112HermiteWeights. -/

public section

open scoped InnerProductSpace ComplexConjugate ENNReal lp

namespace C112

noncomputable section

/-- The Hermite coefficient Hilbert space. -/
abbrev HermiteL2 := ℓ²(ℕ, ℂ)

/-- The standard Hilbert basis of the coefficient space. -/
@[expose] def hermiteBasis : HilbertBasis ℕ ℂ HermiteL2 :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

theorem hermiteBasis_single (n : ℕ) :
    hermiteBasis n = (lp.single 2 n (1 : ℂ) : HermiteL2) := by
  exact hermiteBasis.repr_self n

theorem hermiteBasis_inner (n : ℕ) (x : HermiteL2) : ⟪hermiteBasis n, x⟫_ℂ = x n :=
  (hermiteBasis.repr_apply_apply x n).symm

private theorem norm_bound_mul (w : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ n, |w n| ≤ C) (x : HermiteL2) (n : ℕ) :
    ‖(w n : ℂ) * x n‖ ≤ ‖((C : ℂ) • x) n‖ := by
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)

private def realDiagonal (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, |w n| ≤ C) :
    HermiteL2 →L[ℂ] HermiteL2 := by
  let f : HermiteL2 →ₗ[ℂ] HermiteL2 :=
    { toFun := fun x ↦ ⟨fun n ↦ (w n : ℂ) * x n,
        (lp.memℓp ((C : ℂ) • x)).mono' (norm_bound_mul w hC hw x)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext n
        change (w n : ℂ) * (x n + y n) = (w n : ℂ) * x n + (w n : ℂ) * y n
        exact mul_add ..
      map_smul' := by
        intro c x
        apply lp.ext
        funext n
        change (w n : ℂ) * (c * x n) = c * ((w n : ℂ) * x n)
        ring }
  refine f.mkContinuous C fun x ↦ ?_
  have h : ‖f x‖ ≤ ‖(C : ℂ) • x‖ :=
    lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (norm_bound_mul w hC hw x)
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] using h

private theorem realDiagonal_apply (w : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ n, |w n| ≤ C) (x : HermiteL2) (n : ℕ) :
    realDiagonal w C hC hw x n = (w n : ℂ) * x n := rfl

private theorem diagonal_basis_of_apply (T : HermiteL2 →L[ℂ] HermiteL2)
    (w : ℕ → ℝ) (h : ∀ x n, T x n = (w n : ℂ) * x n) (n : ℕ) :
    T (hermiteBasis n) = (w n : ℂ) • hermiteBasis n := by
  apply lp.ext
  funext m
  rw [h, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hermiteBasis_single]
  by_cases h : m = n
  · rw [h]
  · simp only [lp.single_apply_ne _ _ _ h, mul_zero]

private theorem realDiagonal_basis (w : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ n, |w n| ≤ C) (n : ℕ) :
    realDiagonal w C hC hw (hermiteBasis n) = (w n : ℂ) • hermiteBasis n :=
  diagonal_basis_of_apply _ w (realDiagonal_apply w hC hw) n

private theorem diagonal_selfAdjoint_of_apply (T : HermiteL2 →L[ℂ] HermiteL2)
    (w : ℕ → ℝ) (h : ∀ x n, T x n = (w n : ℂ) * x n) : IsSelfAdjoint T := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.2
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext n
  simp only [h, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

/-- The diagonal coefficient of `J` in (A.6). -/
@[expose] def hermiteJWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The literal residual of the even weight, including the artificial entry. -/
@[expose] def hermiteEvenResidual (s : Fin 3) (n : ℕ) : ℝ :=
  hermiteEvenWeight s n - (1 + hermiteWeightCorrection s / ((n : ℝ) + 1))

/-- The literal residual of the odd weight. -/
@[expose] def hermiteOddResidual (s : Fin 3) (n : ℕ) : ℝ :=
  hermiteOddWeight s n - (1 - hermiteWeightCorrection s / ((n : ℝ) + 1))

private theorem hermiteJWeight_nonneg (n : ℕ) : 0 ≤ hermiteJWeight n := by
  unfold hermiteJWeight
  positivity

private theorem hermiteJWeight_bound (n : ℕ) : |hermiteJWeight n| ≤ 1 := by
  rw [abs_of_nonneg (hermiteJWeight_nonneg n), hermiteJWeight]
  apply (div_le_one (by positivity)).mpr
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

private theorem abs_le_tsum_of_summable {w : ℕ → ℝ}
    (h : Summable (fun n ↦ |w n|)) (n : ℕ) : |w n| ≤ ∑' k, |w k| :=
  h.le_tsum n (fun _ _ ↦ abs_nonneg _)

private def summableDiagonal (w : ℕ → ℝ) (h : Summable (fun n ↦ |w n|)) :
    HermiteL2 →L[ℂ] HermiteL2 :=
  realDiagonal w (∑' n, |w n|) (tsum_nonneg (fun _ ↦ abs_nonneg _)) (abs_le_tsum_of_summable h)

private theorem summableDiagonal_basis (w : ℕ → ℝ)
    (h : Summable (fun n ↦ |w n|)) (n : ℕ) :
    summableDiagonal w h (hermiteBasis n) = (w n : ℂ) • hermiteBasis n :=
  realDiagonal_basis w (tsum_nonneg (fun _ ↦ abs_nonneg _)) (abs_le_tsum_of_summable h) n

/-- The actual bounded operator `J = diag ((n + 1)⁻¹)`. -/
def hermiteJ : HermiteL2 →L[ℂ] HermiteL2 :=
  realDiagonal hermiteJWeight 1 zero_le_one hermiteJWeight_bound

/-- The absolutely summable even diagonal remainder in (A.6). -/
def hermiteRa (s : Fin 3) : HermiteL2 →L[ℂ] HermiteL2 :=
  summableDiagonal (hermiteEvenResidual s) (hermiteResiduals_summable s).1

/-- The absolutely summable odd diagonal remainder in (A.6). -/
def hermiteRb (s : Fin 3) : HermiteL2 →L[ℂ] HermiteL2 :=
  summableDiagonal (hermiteOddResidual s) (hermiteResiduals_summable s).2

/-- The even diagonal in (A.6), with literal coordinate weights proved below. -/
@[expose] def hermiteA (s : Fin 3) : HermiteL2 →L[ℂ] HermiteL2 :=
  1 + (hermiteWeightCorrection s : ℂ) • hermiteJ + hermiteRa s

/-- The odd diagonal in (A.6), with literal coordinate weights proved below. -/
@[expose] def hermiteD (s : Fin 3) : HermiteL2 →L[ℂ] HermiteL2 :=
  1 - (hermiteWeightCorrection s : ℂ) • hermiteJ + hermiteRb s

theorem hermiteA_decomp (s : Fin 3) :
    hermiteA s = 1 + (hermiteWeightCorrection s : ℂ) • hermiteJ + hermiteRa s := rfl

theorem hermiteD_decomp (s : Fin 3) :
    hermiteD s = 1 - (hermiteWeightCorrection s : ℂ) • hermiteJ + hermiteRb s := rfl

private theorem hermiteJ_apply (x : HermiteL2) (n : ℕ) :
    hermiteJ x n = (hermiteJWeight n : ℂ) * x n := rfl

private theorem hermiteRa_apply (s : Fin 3) (x : HermiteL2) (n : ℕ) :
    hermiteRa s x n = (hermiteEvenResidual s n : ℂ) * x n := rfl

private theorem hermiteRb_apply (s : Fin 3) (x : HermiteL2) (n : ℕ) :
    hermiteRb s x n = (hermiteOddResidual s n : ℂ) * x n := rfl

/-- The bounded operator `A_s` acts by the exact even weights of (A.4). -/
theorem hermiteA_apply (s : Fin 3) (x : HermiteL2) (n : ℕ) :
    hermiteA s x n = (hermiteEvenWeight s n : ℂ) * x n := by
  change x n + (hermiteWeightCorrection s : ℂ) * hermiteJ x n + hermiteRa s x n = _
  rw [hermiteJ_apply, hermiteRa_apply]
  simp only [hermiteJWeight, hermiteEvenResidual, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

/-- The bounded operator `D_s` acts by the exact odd weights of (A.4). -/
theorem hermiteD_apply (s : Fin 3) (x : HermiteL2) (n : ℕ) :
    hermiteD s x n = (hermiteOddWeight s n : ℂ) * x n := by
  change x n - (hermiteWeightCorrection s : ℂ) * hermiteJ x n + hermiteRb s x n = _
  rw [hermiteJ_apply, hermiteRb_apply]
  simp only [hermiteJWeight, hermiteOddResidual, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

theorem hermiteA_basis (s : Fin 3) (n : ℕ) :
    hermiteA s (hermiteBasis n) = (hermiteEvenWeight s n : ℂ) • hermiteBasis n :=
  diagonal_basis_of_apply _ _ (hermiteA_apply s) n

theorem hermiteD_basis (s : Fin 3) (n : ℕ) :
    hermiteD s (hermiteBasis n) = (hermiteOddWeight s n : ℂ) • hermiteBasis n :=
  diagonal_basis_of_apply _ _ (hermiteD_apply s) n

theorem hermiteA_selfAdjoint (s : Fin 3) : IsSelfAdjoint (hermiteA s) :=
  diagonal_selfAdjoint_of_apply _ _ (hermiteA_apply s)

theorem hermiteD_selfAdjoint (s : Fin 3) : IsSelfAdjoint (hermiteD s) :=
  diagonal_selfAdjoint_of_apply _ _ (hermiteD_apply s)

private theorem hermiteJWeight_complex (n : ℕ) :
    (hermiteJWeight n : ℂ) = 1 / ((n : ℂ) + 1) := by
  simp only [hermiteJWeight, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add,
    Complex.ofReal_natCast]

theorem hermiteJ_left (n : ℕ) (x : HermiteL2) :
    ⟪hermiteBasis n, hermiteJ x⟫_ℂ = (1 / ((n : ℂ) + 1)) * ⟪hermiteBasis n, x⟫_ℂ := by
  rw [hermiteBasis_inner, hermiteBasis_inner, hermiteJ_apply, hermiteJWeight_complex]

theorem hermiteJ_basis (n : ℕ) :
    hermiteJ (hermiteBasis n) = (1 / ((n : ℂ) + 1)) • hermiteBasis n := by
  rw [← hermiteJWeight_complex]
  exact realDiagonal_basis _ _ _ _

theorem hermiteRa_basis (s : Fin 3) (n : ℕ) :
    hermiteRa s (hermiteBasis n) = (hermiteEvenResidual s n : ℂ) • hermiteBasis n :=
  summableDiagonal_basis _ (hermiteResiduals_summable s).1 n

theorem hermiteRb_basis (s : Fin 3) (n : ℕ) :
    hermiteRb s (hermiteBasis n) = (hermiteOddResidual s n : ℂ) • hermiteBasis n :=
  summableDiagonal_basis _ (hermiteResiduals_summable s).2 n

theorem hermiteJ_selfAdjoint : IsSelfAdjoint hermiteJ :=
  diagonal_selfAdjoint_of_apply _ _ hermiteJ_apply

private theorem hermiteJ_basis_norm (n : ℕ) :
    ‖hermiteJ (hermiteBasis n)‖ = hermiteJWeight n := by
  rw [hermiteJ_basis, ← hermiteJWeight_complex, norm_smul, hermiteBasis.orthonormal.norm_eq_one,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hermiteJWeight_nonneg n)]

/-- The square sum of basis-image norms of the actual diagonal `J` is finite. -/
theorem hermiteJ_sq_summable : Summable (fun n ↦ ‖hermiteJ (hermiteBasis n)‖ ^ 2) := by
  simp_rw [hermiteJ_basis_norm, hermiteJWeight, div_pow, one_pow]
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

/-- The absolute diagonal sum of `J` is the divergent harmonic series. -/
theorem hermiteJ_norm_not_summable : ¬Summable (fun n ↦ ‖hermiteJ (hermiteBasis n)‖) := by
  simp_rw [hermiteJ_basis_norm, hermiteJWeight]
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The adjoint has the same square sum on the same basis. -/
theorem hermiteJ_adjoint_sq_summable :
    Summable (fun n ↦ ‖hermiteJ.adjoint (hermiteBasis n)‖ ^ 2) := by
  rw [hermiteJ_selfAdjoint.adjoint_eq]
  exact hermiteJ_sq_summable

theorem hermiteRa_coeff_summable (s : Fin 3) :
    Summable (fun n ↦ ‖(hermiteEvenResidual s n : ℂ)‖) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, hermiteEvenResidual] using
    (hermiteResiduals_summable s).1

theorem hermiteRb_coeff_summable (s : Fin 3) :
    Summable (fun n ↦ ‖(hermiteOddResidual s n : ℂ)‖) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, hermiteOddResidual] using
    (hermiteResiduals_summable s).2

theorem hermiteRa_summable (s : Fin 3) : Summable (fun n ↦ ‖hermiteRa s (hermiteBasis n)‖) := by
  simpa only [hermiteRa_basis, norm_smul, hermiteBasis.orthonormal.norm_eq_one, mul_one] using
    hermiteRa_coeff_summable s

theorem hermiteRb_summable (s : Fin 3) : Summable (fun n ↦ ‖hermiteRb s (hermiteBasis n)‖) := by
  simpa only [hermiteRb_basis, norm_smul, hermiteBasis.orthonormal.norm_eq_one, mul_one] using
    hermiteRb_coeff_summable s

private def realVector (f : ℕ → ℝ) (hf : Summable (fun n ↦ f n ^ 2)) : HermiteL2 :=
  ⟨fun n ↦ (f n : ℂ), memℓp_gen (by
    have hexp : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simpa only [hexp, Real.rpow_natCast, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hf)⟩

/-- The exact square-summable even vector of (A.7). -/
def hermiteAlpha : HermiteL2 :=
  realVector (fun n ↦ hermiteEvenAmplitude n / ((n : ℝ) + 1)) hermiteAlpha_summable

/-- The exact square-summable odd vector of (A.7). -/
def hermiteBeta : HermiteL2 :=
  realVector (fun n ↦ hermiteOddAmplitude n / ((n : ℝ) + 1)) hermiteBeta_summable

theorem hermiteAlpha_inner (n : ℕ) :
    ⟪hermiteBasis n, hermiteAlpha⟫_ℂ =
      (hermiteEvenAmplitude n : ℂ) * (1 / ((n : ℂ) + 1)) := by
  rw [hermiteBasis_inner]
  change ((hermiteEvenAmplitude n / ((n : ℝ) + 1) : ℝ) : ℂ) = _
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    mul_one_div]

theorem hermiteBeta_inner (n : ℕ) :
    ⟪hermiteBeta, hermiteBasis n⟫_ℂ =
      (hermiteOddAmplitude n : ℂ) * (1 / ((n : ℂ) + 1)) := by
  rw [← inner_conj_symm, hermiteBasis_inner]
  change conj ((hermiteOddAmplitude n / ((n : ℝ) + 1) : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    mul_one_div]

end

end C112

end
