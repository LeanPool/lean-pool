/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.CQPullback
public import LeanPool.C149.C003B.UmegakiHessian

/-!
# Integrating the resolvent loss for classical-quantum outputs

Hilbert–Schmidt coordinate pairings agree with trace evaluations of the resolvent.
Integrating the overlap-loss comparison gives a bound for the noncommuting BKM form.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
namespace C149.PhysicalHS
open C003B C003B.ArithmeticResolvent C003B.UmegakiHessian
variable {k : Type*} [Fintype k] [DecidableEq k]

lemma arithmetic_vec (R X : Matrix (Q k) (Q k) ℂ) (t : ℝ) :
    arithmetic R t *ᵥ vec X = vec (ArithmeticResolvent.arithmetic R t X) := by
  simp only [arithmetic, add_mulVec, smul_mulVec, lr_action, mul_one, one_mul,
    ArithmeticResolvent.arithmetic, vec_add, vec_smul]
  rfl

/-- Equality between the matrix inverse on HS coordinates and the actual
noncommuting arithmetic resolvent. -/
theorem inverse_arithmetic_vec (R : Matrix (Q k) (Q k) ℂ) (hR : R.PosDef)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Matrix (Q k) (Q k) ℂ) :
    (arithmetic R t)⁻¹ *ᵥ vec X = vec (faithfulResolvent R hR t X) := by
  have hunit := (arithmetic_posDef hR ht.1 ht.2).isUnit
  have he := arithmetic_vec R (faithfulResolvent R hR t X) t
  rw [arithmetic_faithfulResolvent R hR t ht] at he
  rw [← he, mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    one_mulVec]

/-- Literal HS/trace pairing equivalence; the tangent need not commute with R. -/
theorem inverse_arithmetic_pairing (R : Matrix (Q k) (Q k) ℂ) (hR : R.PosDef)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Matrix (Q k) (Q k) ℂ)
    (hX : X.IsHermitian) :
    star (vec X) ⬝ᵥ ((arithmetic R t)⁻¹ *ᵥ vec X) =
      Matrix.trace (X * faithfulResolvent R hR t X) := by
  rw [inverse_arithmetic_vec R hR t ht X, star_vec_dotProduct_vec, hX]

omit [DecidableEq k] in
lemma pinched_quadratic_restrict (M : Matrix (HS k) (HS k) ℂ)
    (Y W : Matrix k k ℂ) :
    star (vec (reference Y W)) ⬝ᵥ (M *ᵥ vec (reference Y W)) =
      star (Sum.elim (vec Y) (vec W)) ⬝ᵥ
        (M.submatrix diagonalCoordinate diagonalCoordinate *ᵥ Sum.elim (vec Y) (vec W)) := by
  have hd (i : DO k) : vec (reference Y W) (coordinates (.inl i)) =
      Sum.elim (vec Y) (vec W) i := congrFun (pinched_vec_diagonal Y W) i
  have ho (i : DO k) : vec (reference Y W) (coordinates (.inr i)) = 0 :=
    congrFun (pinched_vec_off Y W) i
  simp only [dotProduct, mulVec]
  rw [← Equiv.sum_comp (coordinates (k:=k)), Fintype.sum_sum_type]
  simp only [ho, Pi.star_apply, star_zero, zero_mul,
    Finset.sum_const_zero, add_zero, hd]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (coordinates (k:=k)), Fintype.sum_sum_type]
  simp only [ho, mul_zero, Finset.sum_const_zero, add_zero, hd,
    submatrix_apply, diagonalCoordinate]

omit [DecidableEq k] in
lemma output_pairing_pullback (V X : Matrix (Q k) (Q k) ℂ)
    (M : Matrix (HS k) (HS k) ℂ) :
    star (vec (V*X*Vᴴ)) ⬝ᵥ (M *ᵥ vec (V*X*Vᴴ)) =
      star (vec X) ⬝ᵥ (((congruence V)ᴴ * M * congruence V) *ᵥ vec X) := by
  rw [← congruence_action V X, star_mulVec]
  simp only [dotProduct_mulVec, vecMul_vecMul, mulVec_mulVec, mul_assoc]

omit [Fintype k] [DecidableEq k] in
lemma reference_isHermitian (Y W : Matrix k k ℂ) (hY : Y.IsHermitian) (hW : W.IsHermitian) :
    (reference Y W).IsHermitian := by
  change (reference Y W)ᴴ = reference Y W
  simp only [reference, fromBlocks_conjTranspose, hY.eq, hW.eq, conjTranspose_zero]

omit [DecidableEq k] in
lemma congruence_isHermitian (V X : Matrix (Q k) (Q k) ℂ) (hX : X.IsHermitian) :
    (V*X*Vᴴ).IsHermitian := by
  change (V*X*Vᴴ)ᴴ = V*X*Vᴴ
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hX.eq, mul_assoc]

theorem cqOutput_posDef {R : Matrix (Q k) (Q k) ℂ} (hR : R.PosDef)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    (cqVectors v*R*(cqVectors v)ᴴ).PosDef := by
  exact (cqVectors_isUnit hv hv1).posDef_star_right_conjugate_iff.mpr hR

/-- Real quadratic evaluation is monotone for the actual HS matrix order. -/
lemma real_quadratic_mono {n : Type*} [Fintype n] {M N : Matrix n n ℂ}
    (hMN : M ≤ N) (x : n → ℂ) :
    (star x ⬝ᵥ (M *ᵥ x)).re ≤ (star x ⬝ᵥ (N *ᵥ x)).re := by
  have hp := (Matrix.le_iff.mp hMN).dotProduct_mulVec_nonneg x
  have hr := (Complex.nonneg_iff.mp hp).1
  simp only [sub_mulVec, dotProduct_sub, Complex.sub_re] at hr
  exact sub_nonneg.mp hr

/-- The source's pointwise scalar inequality, now in literal noncommuting
resolvent trace pairings at the input and the two actual pure-CQ outputs. -/
theorem cq_resolvent_trace_loss_comparison {A B Y W : Matrix k k ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hY : Y.IsHermitian) (hW : W.IsHermitian)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {c v : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1) :
    (c^2*(1-v^2)/(v^2*(1-c^2))) *
      (PositiveTrace.rTr (reference Y W * faithfulResolvent (reference A B)
        (reference_posDef hA hB) t (reference Y W)) -
      PositiveTrace.rTr ((cqVectors v*reference Y W*(cqVectors v)ᴴ) *
        faithfulResolvent (cqVectors v*reference A B*(cqVectors v)ᴴ)
          (cqOutput_posDef (reference_posDef hA hB) (le_trans hc.le hcv) hv) t
          (cqVectors v*reference Y W*(cqVectors v)ᴴ))) ≤
      PositiveTrace.rTr (reference Y W * faithfulResolvent (reference A B)
        (reference_posDef hA hB) t (reference Y W)) -
      PositiveTrace.rTr ((cqVectors c*reference Y W*(cqVectors c)ᴴ) *
        faithfulResolvent (cqVectors c*reference A B*(cqVectors c)ᴴ)
          (cqOutput_posDef (reference_posDef hA hB) hc.le (lt_of_le_of_lt hcv hv)) t
          (cqVectors c*reference Y W*(cqVectors c)ᴴ)) := by
  have hX := reference_isHermitian Y W hY hW
  have hinput := inverse_arithmetic_pairing (reference A B) (reference_posDef hA hB) t ht
    (reference Y W) hX
  have hin : (star (Sum.elim (vec Y) (vec W)) ⬝ᵥ
      (((arithmetic (reference A B) t)⁻¹).submatrix diagonalCoordinate diagonalCoordinate *ᵥ
        Sum.elim (vec Y) (vec W))).re =
      PositiveTrace.rTr (reference Y W * faithfulResolvent (reference A B)
        (reference_posDef hA hB) t (reference Y W)) := by
    rw [← pinched_quadratic_restrict, hinput]
    rfl
  have hout (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
      (star (Sum.elim (vec Y) (vec W)) ⬝ᵥ
        (cqDiagonalOutput A B t u *ᵥ Sum.elim (vec Y) (vec W))).re =
      PositiveTrace.rTr ((cqVectors u*reference Y W*(cqVectors u)ᴴ) *
        faithfulResolvent (cqVectors u*reference A B*(cqVectors u)ᴴ)
          (cqOutput_posDef (reference_posDef hA hB) hu hu1) t
          (cqVectors u*reference Y W*(cqVectors u)ᴴ)) := by
    rw [cqDiagonalOutput, ← pinched_quadratic_restrict, ← output_pairing_pullback,
      inverse_arithmetic_pairing _ (cqOutput_posDef (reference_posDef hA hB) hu hu1) t ht
        _ (congruence_isHermitian _ _ hX)]
    rfl
  have hm := real_quadratic_mono
    (physical_cq_resolvent_loss_comparison hA hB ht.1 ht.2 hc hcv hv)
    (Sum.elim (vec Y) (vec W))
  simpa only [smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub,
    Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hin,
    hout v (le_trans hc.le hcv) hv, hout c hc.le (lt_of_le_of_lt hcv hv)] using hm

/-- Literal real BKM form of the actual noncommuting logarithm differential. -/
def faithfulBKM {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ) (hR : R.PosDef) (X : Matrix n n ℂ) : ℝ :=
  PositiveTrace.rTr (X * faithfulDividedLog R hR X)

/-- Continuous real-linear map given by the real trace after left multiplication. -/
def tracePairingCLM {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  rTrCLM.comp (ContinuousLinearMap.mul ℝ (Matrix n n ℂ) X)

lemma intervalIntegrable_resolvent_trace {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ) (hR : R.PosDef) (X : Matrix n n ℂ) :
    IntervalIntegrable (fun t => PositiveTrace.rTr (X * faithfulResolvent R hR t X))
      volume 0 1 := by
  have hc : ContinuousOn (fun t => faithfulResolvent R hR t X) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_spectralResolvent hR.isHermitian.eigenvectorUnitary
      hR.isHermitian.eigenvalues hR.eigenvalues_pos X
  have hc' := (tracePairingCLM X).continuous.comp_continuousOn hc
  change ContinuousOn (fun t => PositiveTrace.rTr (X * faithfulResolvent R hR t X))
    (Set.Icc (0 : ℝ) 1) at hc'
  apply ContinuousOn.intervalIntegrable
  simpa only [Set.uIcc_of_le zero_le_one] using hc'

/-- Actual real scalar t integral, derived from the proved matrix-valued
resolvent integral by a continuous real-linear trace pairing. -/
theorem integral_resolvent_trace {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ) (hR : R.PosDef) (X : Matrix n n ℂ) :
    (∫ t in (0 : ℝ)..1, PositiveTrace.rTr (X * faithfulResolvent R hR t X)) =
      faithfulBKM R hR X := by
  have h := (tracePairingCLM X).intervalIntegral_comp_comm
    (intervalIntegrable_faithfulResolvent R hR X)
  rw [integral_faithfulResolvent] at h
  exact h

/-- Actual DRE23 BKM overlap-loss comparison for noncommuting faithful helper
blocks and arbitrary Hermitian pinched tangents. -/
theorem cq_bkm_loss_comparison {A B Y W : Matrix k k ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hY : Y.IsHermitian) (hW : W.IsHermitian)
    {c v : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1) :
    (c^2*(1-v^2)/(v^2*(1-c^2))) *
      (faithfulBKM (reference A B) (reference_posDef hA hB) (reference Y W) -
       faithfulBKM (cqVectors v*reference A B*(cqVectors v)ᴴ)
        (cqOutput_posDef (reference_posDef hA hB) (le_trans hc.le hcv) hv)
        (cqVectors v*reference Y W*(cqVectors v)ᴴ)) ≤
      faithfulBKM (reference A B) (reference_posDef hA hB) (reference Y W) -
       faithfulBKM (cqVectors c*reference A B*(cqVectors c)ᴴ)
        (cqOutput_posDef (reference_posDef hA hB) hc.le (lt_of_le_of_lt hcv hv))
        (cqVectors c*reference Y W*(cqVectors c)ᴴ) := by
  have hi := intervalIntegrable_resolvent_trace (reference A B) (reference_posDef hA hB)
    (reference Y W)
  have ho (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) := intervalIntegrable_resolvent_trace
    (cqVectors u*reference A B*(cqVectors u)ᴴ)
    (cqOutput_posDef (reference_posDef hA hB) hu hu1)
    (cqVectors u*reference Y W*(cqVectors u)ᴴ)
  have hm := intervalIntegral.integral_mono_on zero_le_one
    ((hi.sub (ho v (le_trans hc.le hcv) hv)).const_mul
      (c^2*(1-v^2)/(v^2*(1-c^2))))
    (hi.sub (ho c hc.le (lt_of_le_of_lt hcv hv)))
    (fun t ht => cq_resolvent_trace_loss_comparison hA hB hY hW ht hc hcv hv)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi (ho v (le_trans hc.le hcv) hv),
    intervalIntegral.integral_sub hi (ho c hc.le (lt_of_le_of_lt hcv hv)),
    integral_resolvent_trace, integral_resolvent_trace, integral_resolvent_trace] at hm
  exact hm


end C149.PhysicalHS
