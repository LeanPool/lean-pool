/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalComplexCandidate
public import LeanPool.C149.C149.LocalProjectionUniqueness

/-! Genuine physical W/F projector restrictions on every
actual degree-one two-eigenvalue plane. No source optimizer claim here. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43LocalPhysicalProjector
open C149.DRE43LocalPlaneFrame C149.DRE43LocalRootScale
open C149.DRE43LocalRangeTransport C149.DRE43LocalComplexCandidate
open C149.DRE43LocalProjectionUniqueness C149.DRE43LocalMatrixDraft
open C149.HelperPlaneWhitening C149.HelperPlaneRank
open C149.ProjectionPlaneInterface C149.TwoEigenvalueGeometricWrapper
open C149.ActualPlaneProjectors

theorem matRange_smul_ne_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (s : ℂ) (hs : s ≠ 0) : matRange (s • A)=matRange A := by
  apply range_eq_of_factors (s • A) A (s⁻¹ • 1) (s • 1)
  · simp [smul_smul, hs]
  · simp

theorem local_hZero_pos (p q t : ℝ) (_hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (ht0 : 0 ≤ t) : 0<hZero p q t := by
  have h : 0≤(p-q)*t :=
    mul_nonneg (sub_nonneg.mpr hqp.le) ht0
  dsimp [hZero]
  nlinarith

theorem local_hOne_pos (p q t : ℝ) (_hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (ht1 : t ≤ 1) : 0<hOne p q t := by
  have h : 0≤(p-q)*(1-t) :=
    mul_nonneg (sub_nonneg.mpr hqp.le) (sub_nonneg.mpr ht1)
  dsimp [hOne]
  nlinarith

theorem compressed_W_projector_eq {N : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ) (hW : Wᴴ * W = 1)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    (planeFrame d i)ᴴ*(W*Wᴴ)*planeFrame d i =
      wProjC p q (d.h i) (d.r i) := by
  let V := planeFrame d i
  let PW := W*Wᴴ
  let t := d.h i
  let r := d.r i
  have ht0 := (d.high_mem i).1
  have ht1 := (d.high_mem i).2
  have hr := d.coupling_square i
  have hh1 : hOne p q t≠0 :=
    (local_hOne_pos p q t hp hq hqp ht1).ne'
  have hV := planeFrame_gram d i
  have hComm : PW*(V*Vᴴ)=(V*Vᴴ)*PW := by
    rw [planeFrame_projection]
    exact (actual_W_plane_projector_commutes hN p q hp hq W hW d i).symm
  have hPWh : PW.IsHermitian := by
    change PWᴴ=PW
    simp [PW, Matrix.conjTranspose_mul]
  have hPWsq : PW*PW=PW := by
    dsimp [PW]
    calc
      (W*Wᴴ)*(W*Wᴴ)=W*(Wᴴ*W)*Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W*Wᴴ := by rw [hW, Matrix.mul_one]
  have hAh : (Vᴴ*PW*V).IsHermitian := by
    change (Vᴴ*PW*V)ᴴ=Vᴴ*PW*V
    simp [Matrix.conjTranspose_mul, hPWh.eq, Matrix.mul_assoc]
  have hAsq : (Vᴴ*PW*V)*(Vᴴ*PW*V)=Vᴴ*PW*V := by
    have h := compression_mul V PW PW hV hComm
    rw [hPWsq] at h
    exact h.symm
  have hrange := actual_W_compressed_range hN p q hp hq W hW d i hdeg
  rw [rootMatC_inverse N hN p q hp hq] at hrange
  simp only [Matrix.smul_mul] at hrange
  have hs : (((scale N p q:ℝ):ℂ)⁻¹)≠0 := by
    have hsp : ((scale N p q:ℝ):ℂ)≠0 := by
      exact_mod_cast (scale_pos N hN p q hp hq).ne'
    exact inv_ne_zero hsp
  rw [matRange_smul_ne_zero _ _ hs] at hrange
  have hrange' : matRange (Vᴴ*PW*V)=matRange (wProjC p q t r) :=
    hrange.trans (wProjC_range p q t r hp.le hq.le hr hh1).symm
  exact orthogonal_projector_eq_of_range (Vᴴ*PW*V)
    (wProjC p q t r) hAh (wProjC_hermitian p q t r)
      hAsq (wProjC_sq p q t r hp.le hq.le hr hh1) hrange'

theorem compressed_F_projector_eq {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    (planeFrame d i)ᴴ*(F*Fᴴ)*planeFrame d i =
      fProjC p q (d.h i) (d.r i) := by
  let V := planeFrame d i
  let PF := F*Fᴴ
  let t := d.h i
  let r := d.r i
  have ht0 := (d.high_mem i).1
  have ht1 := (d.high_mem i).2
  have hr := d.coupling_square i
  have hh0 : hZero p q t≠0 :=
    (local_hZero_pos p q t hp hq hqp ht0).ne'
  have hV := planeFrame_gram d i
  have hComm : PF*(V*Vᴴ)=(V*Vᴴ)*PF := by
    rw [planeFrame_projection]
    exact (actual_F_plane_projector_commutes hN p q hp hq F W hF hW hComp d i).symm
  have hPFh : PF.IsHermitian := by
    change PFᴴ=PF
    simp [PF, Matrix.conjTranspose_mul]
  have hPFsq : PF*PF=PF := by
    dsimp [PF]
    calc
      (F*Fᴴ)*(F*Fᴴ)=F*(Fᴴ*F)*Fᴴ := by simp only [Matrix.mul_assoc]
      _ = F*Fᴴ := by rw [hF, Matrix.mul_one]
  have hAh : (Vᴴ*PF*V).IsHermitian := by
    change (Vᴴ*PF*V)ᴴ=Vᴴ*PF*V
    simp [Matrix.conjTranspose_mul, hPFh.eq, Matrix.mul_assoc]
  have hAsq : (Vᴴ*PF*V)*(Vᴴ*PF*V)=Vᴴ*PF*V := by
    have h := compression_mul V PF PF hV hComm
    rw [hPFsq] at h
    exact h.symm
  have hrange := actual_F_compressed_range hN p q hp hq F W hF hW hComp d i hdeg
  rw [rootMatC_inverse N hN p q hp hq] at hrange
  simp only [Matrix.smul_mul] at hrange
  have hs : (((scale N p q:ℝ):ℂ)⁻¹)≠0 := by
    have hsp : ((scale N p q:ℝ):ℂ)≠0 := by
      exact_mod_cast (scale_pos N hN p q hp hq).ne'
    exact inv_ne_zero hsp
  rw [matRange_smul_ne_zero _ _ hs] at hrange
  have hrange' : matRange (Vᴴ*PF*V)=matRange (fProjC p q t r) :=
    hrange.trans (fProjC_range p q t r hp.le hq.le hr hh0).symm
  exact orthogonal_projector_eq_of_range (Vᴴ*PF*V)
    (fProjC p q t r) hAh (fProjC_hermitian p q t r)
      hAsq (fProjC_sq p q t r hp.le hq.le hr hh0) hrange'

end C149.DRE43LocalPhysicalProjector
