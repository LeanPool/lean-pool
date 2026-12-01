/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalPhysicalProjector

/-! Physical mass transport into the actual degree-one
plane, retaining the 1/N helper normalization. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43LocalPhysicalMass
open C149.DRE43LocalPlaneFrame C149.DRE43LocalComplexCandidate
open C149.DRE43LocalCandidate C149.DRE43LocalPhysicalProjector
open C149.DRE43LocalMatrixDraft
open C149.HelperPlaneRank C149.HelperPlaneInvariance
open C149.ProjectionPlaneInterface C149.TwoEigenvalueGeometricWrapper
open C149.HelperPlaneWhitening C003B.BlockGap

theorem plane_trace_transport {k j : Type*}
    [Fintype k] [Fintype j] [DecidableEq j]
    (tau X : Matrix k k ℂ) (V : Matrix k j ℂ)
    (hV : Vᴴ * V = 1)
    (hComm : tau * (V * Vᴴ) = (V * Vᴴ) * tau) :
    rTr (tau*(V*Vᴴ)*X)=rTr ((Vᴴ*tau*V)*(Vᴴ*X*V)) := by
  have hEV : (V*Vᴴ)*V=V := by rw [Matrix.mul_assoc,hV,Matrix.mul_one]
  have hTauV : (V*Vᴴ)*(tau*V)=tau*V := by
    calc
      (V*Vᴴ)*(tau*V)=(tau*(V*Vᴴ))*V := by rw [hComm]; simp only [Matrix.mul_assoc]
      _ = tau*V := by rw [Matrix.mul_assoc,hEV]
  calc
    rTr (tau*(V*Vᴴ)*X)=rTr ((tau*V)*(Vᴴ*X)) := by
      simp only [Matrix.mul_assoc]
    _ = rTr ((Vᴴ*X)*(tau*V)) := rTr_mul_comm _ _
    _ = rTr ((Vᴴ*X*V)*(Vᴴ*tau*V)) := by
      rw [← hTauV]
      simp only [Matrix.mul_assoc]
    _ = rTr ((Vᴴ*tau*V)*(Vᴴ*X*V)) := rTr_mul_comm _ _

theorem repeatedHelper_commutes_plane {N : ℕ}
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (d : PairedNormalForm P) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (i : Fin N) :
    repeatedHelper N p q*planeProjection d i =
      planeProjection d i*repeatedHelper N p q := by
  let B := repeatedRoot N p q
  have hB := root_commutes_plane d p q i
  have hT := repeatedRoot_square N p q hp hq
  rw [← hT]
  calc
    (repeatedRoot N p q*repeatedRoot N p q)*planeProjection d i=
        repeatedRoot N p q*(planeProjection d i*repeatedRoot N p q) := by
      rw [← hB]; simp only [Matrix.mul_assoc]
    _ = planeProjection d i*(repeatedRoot N p q*repeatedRoot N p q) := by
      rw [← Matrix.mul_assoc, hB]
      simp only [Matrix.mul_assoc]

theorem lift_trace (A : Matrix (Fin 2) (Fin 2) ℝ) :
    rTr (lift A)=A.trace := by
  simp [rTr, lift, Matrix.trace]

theorem dMatC_eq_scaled_lift (N : ℕ) (p q : ℝ) :
    dMatC N p q = ((N:ℝ)⁻¹) • lift (dMat p q) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [dMatC, dMat, lift, div_eq_mul_inv]
  all_goals ring

theorem local_W_mass (N : ℕ) (_hN : 0 < N) (p q t r : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    rTr (dMatC N p q*wProjC p q t r)=
      (p*q/hOne p q t)/(N:ℝ) := by
  rw [dMatC_eq_scaled_lift]
  simp only [Matrix.smul_mul, ← lift_mul, wProjC]
  rw [rTr_smul, lift_trace, wProj_physical_mass p q t r hp hq]
  ring

theorem local_F_mass (N : ℕ) (_hN : 0 < N) (p q t r : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    rTr (dMatC N p q*fProjC p q t r)=
      (p*q/hZero p q t)/(N:ℝ) := by
  rw [dMatC_eq_scaled_lift]
  simp only [Matrix.smul_mul, ← lift_mul, fProjC]
  rw [rTr_smul, lift_trace, fProj_physical_mass p q t r hp hq]
  ring

theorem actual_W_plane_mass {N : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ) (hW : Wᴴ * W = 1)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    rTr (repeatedHelper N p q*planeProjection d i*(W*Wᴴ)) =
      (p*q/hOne p q (d.h i))/(N:ℝ) := by
  let V := planeFrame d i
  have hV := planeFrame_gram d i
  have hComm : repeatedHelper N p q*(V*Vᴴ)=
      (V*Vᴴ)*repeatedHelper N p q := by
    rw [planeFrame_projection]
    exact repeatedHelper_commutes_plane d p q hp.le hq.le i
  rw [← planeFrame_projection d i]
  rw [plane_trace_transport (repeatedHelper N p q) (W*Wᴴ) V hV hComm]
  rw [planeFrame_tau d i p q,
    compressed_W_projector_eq hN p q hp hq hqp W hW d i hdeg]
  exact local_W_mass N hN p q (d.h i) (d.r i) hp.le hq.le

theorem actual_F_plane_mass {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    rTr (repeatedHelper N p q*planeProjection d i*(F*Fᴴ)) =
      (p*q/hZero p q (d.h i))/(N:ℝ) := by
  let V := planeFrame d i
  have hV := planeFrame_gram d i
  have hComm : repeatedHelper N p q*(V*Vᴴ)=
      (V*Vᴴ)*repeatedHelper N p q := by
    rw [planeFrame_projection]
    exact repeatedHelper_commutes_plane d p q hp.le hq.le i
  rw [← planeFrame_projection d i]
  rw [plane_trace_transport (repeatedHelper N p q) (F*Fᴴ) V hV hComm]
  rw [planeFrame_tau d i p q,
    compressed_F_projector_eq hN p q hp hq hqp F W hF hW hComp d i hdeg]
  exact local_F_mass N hN p q (d.h i) (d.r i) hp.le hq.le

end C149.DRE43LocalPhysicalMass
