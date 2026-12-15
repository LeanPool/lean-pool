/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149NativeEffectData

/-! Exact Lagrangian and positive-part upper bound for the fixed-generator
problem. The final supporting-slope existence is a separate convex argument;
no exchange of optimizations over generators is used. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.ComparisonEffects
open C003B.BlockGap
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Add the baseline output trace, multiplier-weighted input slack, and positive-part trace of the
pencil. -/
def dualObjective (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi lambda : ℝ) : ℝ :=
  rTr (tau*B1)+lambda*(xi-rTr (tau*G1))+rTr (M tau B0 B1-lambda • N tau G0 G1)⁺

theorem sandwich_isHermitian (tau A : Matrix H H ℂ) (hA : A.IsHermitian) :
    (sandwich tau A).IsHermitian := by
  simpa only [sandwich,sqrt_hermitian] using
    Matrix.isHermitian_mul_mul_conjTranspose (CFC.sqrt tau) hA

theorem pencil_isHermitian (tau G0 G1 B0 B1 : Matrix H H ℂ) (lambda : ℝ)
    (hG0 : G0.IsHermitian) (hG1 : G1.IsHermitian)
    (hB0 : B0.IsHermitian) (hB1 : B1.IsHermitian) :
    (M tau B0 B1-lambda • N tau G0 G1).IsHermitian := by
  exact (sandwich_isHermitian tau _ (hB0.sub hB1)).sub
    ((sandwich_isHermitian tau _ (hG0.sub hG1)).smul (by rfl : IsSelfAdjoint lambda))

theorem lagrangian_coordinates (tau G0 G1 B0 B1 E : Matrix H H ℂ) (xi lambda : ℝ) :
    Y tau B0 B1 E+lambda*(xi-X tau G0 G1 E) =
      rTr (tau*B1)+lambda*(xi-rTr (tau*G1))+
        rTr (E*(M tau B0 B1-lambda • N tau G0 G1)) := by
  simp only [Y_coordinates,X_coordinates,Matrix.mul_sub,Matrix.mul_smul,rTr_sub,rTr_smul]
  ring

/-- Every nonnegative multiplier gives the literal positive-part dual bound. -/
theorem weak_duality (tau G0 G1 B0 B1 E : Matrix H H ℂ) (xi lambda : ℝ)
    (hE : Effect E) (hbudget : X tau G0 G1 E ≤ xi) (hlambda : 0 ≤ lambda)
    (hG0 : G0.IsHermitian) (hG1 : G1.IsHermitian)
    (hB0 : B0.IsHermitian) (hB1 : B1.IsHermitian) :
    Y tau B0 B1 E≤dualObjective tau G0 G1 B0 B1 xi lambda := by
  have hp := (attained_positive_part _ (pencil_isHermitian tau G0 G1 B0 B1 lambda
    hG0 hG1 hB0 hB1)).1 E hE
  have hc := lagrangian_coordinates tau G0 G1 B0 B1 E xi lambda
  have hs := mul_nonneg hlambda (sub_nonneg.mpr hbudget)
  unfold dualObjective
  linarith

/-- At a supporting multiplier with complementary slackness the actual
positive-part dual expression equals the primal value. All matrix maximization
inside this implication is discharged by the proved spectral projector. -/
theorem dual_eq_of_support (tau G0 G1 B0 B1 E : Matrix H H ℂ) (xi lambda : ℝ)
    (hE : Effect E) (hcomp : lambda * (xi - X tau G0 G1 E) = 0)
    (hG0 : G0.IsHermitian) (hG1 : G1.IsHermitian)
    (hB0 : B0.IsHermitian) (hB1 : B1.IsHermitian)
    (hsupport : ∀ F : Matrix H H ℂ, Effect F →
      Y tau B0 B1 F-lambda*X tau G0 G1 F≤Y tau B0 B1 E-lambda*X tau G0 G1 E) :
    dualObjective tau G0 G1 B0 B1 xi lambda=Y tau B0 B1 E := by
  let A := M tau B0 B1-lambda • N tau G0 G1
  have hA : A.IsHermitian := pencil_isHermitian tau G0 G1 B0 B1 lambda hG0 hG1 hB0 hB1
  obtain ⟨P,hP,_,hPA⟩ := (attained_positive_part A hA).2
  have hs := hsupport P hP
  have hLP := lagrangian_coordinates tau G0 G1 B0 B1 P xi lambda
  have hLE := lagrangian_coordinates tau G0 G1 B0 B1 E xi lambda
  have hu := (attained_positive_part A hA).1 E hE
  change rTr (P*A)=rTr A⁺ at hPA
  change rTr (E*A)≤rTr A⁺ at hu
  change Y tau B0 B1 P+lambda*(xi-X tau G0 G1 P) =
    rTr (tau*B1)+lambda*(xi-rTr (tau*G1))+rTr (P*A) at hLP
  change Y tau B0 B1 E+lambda*(xi-X tau G0 G1 E) =
    rTr (tau*B1)+lambda*(xi-rTr (tau*G1))+rTr (E*A) at hLE
  change rTr (tau*B1)+lambda*(xi-rTr (tau*G1))+rTr A⁺=Y tau B0 B1 E
  linarith

end C149.ComparisonEffects
