/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalPhysicalOverlap
public import LeanPool.C149.C149.LocalIdempotentInverse
public import LeanPool.C149.C149.DRE43AmbientBonus
public import LeanPool.C149.C149.OnePlaneScalar

/-! The genuine ambient inverse-dual bonus on an actual
degree-one physical plane. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43LocalPhysicalBonus
open C149.DRE43LocalPlaneFrame C149.DRE43LocalPhysicalOverlap
open C149.DRE43LocalPhysicalMass
open C149.DRE43LocalComplexCandidate C149.DRE43LocalPhysicalProjector
open C149.DRE43LocalCandidate
open C149.DRE43LocalCompressedInverse C149.DRE43LocalIdempotentInverse
open C149.DRE43LocalRangeTransport C149.HelperPlaneRank
open C149.HelperPlaneWhitening C149.ProjectionPlaneInterface
open C149.TwoEigenvalueGeometricWrapper C149.ActualPlaneProjectors
open C149.DRE43AmbientBonus
open C003B.BlockGap

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem triple_posSemidef_le_one (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1) :
    let PF := F*Fᴴ
    let PW := W*Wᴴ
    (PF*PW*PF).PosSemidef ∧ PF*PW*PF ≤ (1 : Matrix k k ℂ) := by
  let PF := F*Fᴴ
  let PW := W*Wᴴ
  change (PF*PW*PF).PosSemidef ∧ PF*PW*PF ≤ (1 : Matrix k k ℂ)
  have hPFh : PFᴴ=PF := by simp [PF, Matrix.conjTranspose_mul]
  have hT : (PF*PW*PF).PosSemidef := by
    convert Matrix.posSemidef_self_mul_conjTranspose (PF*W) using 1
    simp [PF, PW, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hleft :=
    (C149.TwoEigenvalueBonus.frame_complement_posSemidef W hW).mul_mul_conjTranspose_same PF
  have hright := C149.TwoEigenvalueBonus.frame_complement_posSemidef F hF
  have hPFsq : PF*PF=PF := by
    dsimp [PF]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F, hF, Matrix.one_mul]
  have hsum : (1-PF)+(PF-PF*PW*PF)=1-PF*PW*PF := by
    module
  have hmid : (PF-PF*PW*PF).PosSemidef := by
    convert hleft using 1
    rw [hPFh]
    change PF - PF * PW * PF = PF * (1-PW) * PF
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc, hPFsq]
  refine ⟨hT, Matrix.le_iff.mpr ?_⟩
  rw [← hsum]
  exact hright.add hmid

theorem triple_core_isUnit (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    IsUnit ((1 : Matrix k k ℂ)-c^2 •
      ((F*Fᴴ)*(W*Wᴴ)*(F*Fᴴ))) := by
  have hT := triple_posSemidef_le_one F W hF hW
  have hd : 0<1-c^2*(1:ℝ)^2 := by nlinarith
  exact (C149.TwoEigenvalueBonus.schur_bounds
    ((F*Fᴴ)*(W*Wᴴ)*(F*Fᴴ)) c 1 hT.1
      (by simpa using hT.2) hd).1.isUnit

omit [Fintype k] [DecidableEq k] in
theorem real_smul_eq_complex_smul (s : ℝ) (T : Matrix k k ℂ) :
    s • T = (s:ℂ) • T := by
  ext i j
  simp [smul_eq_mul, Complex.real_smul]

theorem compressed_idempotent_inverse
    {j : Type*} [Fintype j] [DecidableEq j]
    (T : Matrix k k ℂ) (U : Matrix j j ℂ)
    (V : Matrix k j ℂ) (hV : Vᴴ * V = 1)
    (hComm : T * (V * Vᴴ) = (V * Vᴴ) * T)
    (hU : U * U = U) (s u : ℂ)
    (hLoc : Vᴴ * T * V = u • U)
    (hUnit : IsUnit ((1 : Matrix k k ℂ) - s • T))
    (hden : 1 - s * u ≠ 0) :
    Vᴴ*(((1:Matrix k k ℂ)-s • T)⁻¹-1)*V =
      (s*u/(1-s*u)) • U := by
  let A : Matrix k k ℂ := 1-s • T
  have hAcomm : A*(V*Vᴴ)=(V*Vᴴ)*A := by
    dsimp [A]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
    rw [hComm]
  have hAcomp : Vᴴ*A*V=1-(s*u) • U := by
    dsimp [A]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, hV, hLoc, smul_smul]
  have hInv := compressed_inverse_of_reducing A V hV hUnit hAcomm
  calc
    Vᴴ*(A⁻¹-1)*V = (Vᴴ*A*V)⁻¹-1 := by
      rw [hInv]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_assoc, hV]
    _ = (s*u/(1-s*u)) • U := by
      rw [hAcomp]
      exact inverse_one_sub_smul_idempotent U hU (s*u) hden

theorem actual_F_core_inverse_local {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hpq1 : p + q = 1) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    (planeFrame d i)ᴴ *
      (((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) -
        c^2 • ((F*Fᴴ)*(W*Wᴴ)*(F*Fᴴ)))⁻¹-1) * planeFrame d i =
      (((c^2*(1-zAngle p q (d.h i)))/
        (1-c^2*(1-zAngle p q (d.h i))):ℝ):ℂ) •
        fProjC p q (d.h i) (d.r i) := by
  let V := planeFrame d i
  let PF := F*Fᴴ
  let PW := W*Wᴴ
  let T := PF*PW*PF
  let U := fProjC p q (d.h i) (d.r i)
  let z := zAngle p q (d.h i)
  have ht0 := (d.high_mem i).1
  have ht1 := (d.high_mem i).2
  have hr := d.coupling_square i
  have h0 : C149.DRE43LocalMatrixDraft.hZero p q (d.h i)≠0 :=
    (local_hZero_pos p q (d.h i) hp hq hqp ht0).ne'
  have hz := C149.OnePlaneScalar.zAngle_bounds p q (d.h i)
    hp hq hqp.le hpq1 ht0 ht1
  have hzEq : zAngle p q (d.h i) =
      C149.OnePlaneScalar.zAngle p q (d.h i) := by
    rw [C149.OnePlaneScalar.zAngle_formula p q (d.h i)
      hp hq hqp.le hpq1 ht0 ht1]
    dsimp [zAngle, C149.DRE43LocalMatrixDraft.hZero,
      C149.DRE43LocalMatrixDraft.hOne, C149.OnePlaneScalar.hZero,
      C149.OnePlaneScalar.hOne]
    congr 1
    ring
  rw [← hzEq] at hz
  have hz0 : 0≤z := by
    change 0≤zAngle p q (d.h i)
    nlinarith [mul_pos hp hq]
  have hc2 : c^2<1 := by nlinarith
  have hcz : 0≤c^2*z := mul_nonneg (sq_nonneg c) hz0
  have hdreal : 0<1-c^2*(1-z) := by
    nlinarith
  have hd : (1-(c^2:ℂ)*((1-z:ℝ):ℂ))≠0 := by
    exact_mod_cast hdreal.ne'
  have hCommF : PF*(V*Vᴴ)=(V*Vᴴ)*PF := by
    rw [planeFrame_projection]
    exact (actual_F_plane_projector_commutes hN p q hp hq F W hF hW hComp d i).symm
  have hCommW : PW*(V*Vᴴ)=(V*Vᴴ)*PW := by
    rw [planeFrame_projection]
    exact (actual_W_plane_projector_commutes hN p q hp hq W hW d i).symm
  have hCommT : T*(V*Vᴴ)=(V*Vᴴ)*T := by
    dsimp [T]
    calc
      (PF*PW*PF)*(V*Vᴴ)=PF*PW*((V*Vᴴ)*PF) := by
        rw [← hCommF]; simp only [Matrix.mul_assoc]
      _ = PF*((V*Vᴴ)*PW)*PF := by
        rw [← hCommW]; simp only [Matrix.mul_assoc]
      _ = (V*Vᴴ)*(PF*PW*PF) := by
        calc
          PF*((V*Vᴴ)*PW)*PF = (PF*(V*Vᴴ))*(PW*PF) := by
            simp only [Matrix.mul_assoc]
          _ = (V*Vᴴ)*(PF*PW*PF) := by
            rw [hCommF]
            simp only [Matrix.mul_assoc]
  have hLoc : Vᴴ*T*V = ((1-z:ℝ):ℂ) • U := by
    dsimp [T, z, U]
    rw [actual_FWF_overlap hN p q hp hq hqp F W hF hW hComp d i hdeg]
    rw [compressed_F_projector_eq hN p q hp hq hqp F W hF hW hComp d i hdeg]
    exact (real_smul_eq_complex_smul (1-zAngle p q (d.h i))
      (fProjC p q (d.h i) (d.r i))).symm
  have hUnit : IsUnit ((1:Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)-
      (c^2:ℂ) • T) := by
    simpa only [real_smul_eq_complex_smul, Complex.ofReal_pow] using
      (triple_core_isUnit F W hF hW c hc hc1)
  have hInv := compressed_idempotent_inverse T U V (planeFrame_gram d i)
    hCommT (fProjC_sq p q (d.h i) (d.r i) hp.le hq.le hr h0)
    (c^2:ℂ) ((1-z:ℝ):ℂ) hLoc hUnit hd
  change Vᴴ*((1-c^2 • T)⁻¹-1)*V =
    (((c^2*(1-z))/(1-c^2*(1-z)):ℝ):ℂ) • U
  rw [real_smul_eq_complex_smul]
  simpa only [Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one] using hInv

theorem actual_W_core_inverse_local {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hpq1 : p + q = 1) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    (planeFrame d i)ᴴ *
      (((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) -
        c^2 • ((W*Wᴴ)*(F*Fᴴ)*(W*Wᴴ)))⁻¹-1) * planeFrame d i =
      (((c^2*(1-zAngle p q (d.h i)))/
        (1-c^2*(1-zAngle p q (d.h i))):ℝ):ℂ) •
        wProjC p q (d.h i) (d.r i) := by
  let V := planeFrame d i
  let PF := F*Fᴴ
  let PW := W*Wᴴ
  let T := PW*PF*PW
  let U := wProjC p q (d.h i) (d.r i)
  let z := zAngle p q (d.h i)
  have ht0 := (d.high_mem i).1
  have ht1 := (d.high_mem i).2
  have hr := d.coupling_square i
  have h1 : C149.DRE43LocalMatrixDraft.hOne p q (d.h i)≠0 :=
    (local_hOne_pos p q (d.h i) hp hq hqp ht1).ne'
  have hz := C149.OnePlaneScalar.zAngle_bounds p q (d.h i)
    hp hq hqp.le hpq1 ht0 ht1
  have hzEq : zAngle p q (d.h i) =
      C149.OnePlaneScalar.zAngle p q (d.h i) := by
    rw [C149.OnePlaneScalar.zAngle_formula p q (d.h i)
      hp hq hqp.le hpq1 ht0 ht1]
    dsimp [zAngle, C149.DRE43LocalMatrixDraft.hZero,
      C149.DRE43LocalMatrixDraft.hOne, C149.OnePlaneScalar.hZero,
      C149.OnePlaneScalar.hOne]
    congr 1
    ring
  rw [← hzEq] at hz
  have hz0 : 0≤z := by
    change 0≤zAngle p q (d.h i)
    nlinarith [mul_pos hp hq]
  have hc2 : c^2<1 := by nlinarith
  have hcz : 0≤c^2*z := mul_nonneg (sq_nonneg c) hz0
  have hdreal : 0<1-c^2*(1-z) := by
    nlinarith
  have hd : (1-(c^2:ℂ)*((1-z:ℝ):ℂ))≠0 := by
    exact_mod_cast hdreal.ne'
  have hCommF : PF*(V*Vᴴ)=(V*Vᴴ)*PF := by
    rw [planeFrame_projection]
    exact (actual_F_plane_projector_commutes hN p q hp hq F W hF hW hComp d i).symm
  have hCommW : PW*(V*Vᴴ)=(V*Vᴴ)*PW := by
    rw [planeFrame_projection]
    exact (actual_W_plane_projector_commutes hN p q hp hq W hW d i).symm
  have hCommT : T*(V*Vᴴ)=(V*Vᴴ)*T := by
    dsimp [T]
    calc
      (PW*PF*PW)*(V*Vᴴ)=PW*PF*((V*Vᴴ)*PW) := by
        rw [← hCommW]; simp only [Matrix.mul_assoc]
      _ = PW*((V*Vᴴ)*PF)*PW := by
        rw [← hCommF]; simp only [Matrix.mul_assoc]
      _ = (V*Vᴴ)*(PW*PF*PW) := by
        calc
          PW*((V*Vᴴ)*PF)*PW = (PW*(V*Vᴴ))*(PF*PW) := by
            simp only [Matrix.mul_assoc]
          _ = (V*Vᴴ)*(PW*PF*PW) := by
            rw [hCommW]
            simp only [Matrix.mul_assoc]
  have hLoc : Vᴴ*T*V = ((1-z:ℝ):ℂ) • U := by
    dsimp [T, z, U]
    rw [actual_WFW_overlap hN p q hp hq hqp F W hF hW hComp d i hdeg]
    rw [compressed_W_projector_eq hN p q hp hq hqp W hW d i hdeg]
    exact (real_smul_eq_complex_smul (1-zAngle p q (d.h i))
      (wProjC p q (d.h i) (d.r i))).symm
  have hUnit : IsUnit ((1:Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)-
      (c^2:ℂ) • T) := by
    simpa only [real_smul_eq_complex_smul, Complex.ofReal_pow] using
      (triple_core_isUnit W F hW hF c hc hc1)
  have hInv := compressed_idempotent_inverse T U V (planeFrame_gram d i)
    hCommT (wProjC_sq p q (d.h i) (d.r i) hp.le hq.le hr h1)
    (c^2:ℂ) ((1-z:ℝ):ℂ) hLoc hUnit hd
  change Vᴴ*((1-c^2 • T)⁻¹-1)*V =
    (((c^2*(1-z))/(1-c^2*(1-z)):ℝ):ℂ) • U
  rw [real_smul_eq_complex_smul]
  simpa only [Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one] using hInv



theorem actual_bonus_compression {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hpq1 : p + q = 1) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    (planeFrame d i)ᴴ*(ambientBonusDensity c F W)*planeFrame d i =
      ((((1-c^2)*(c^2*(1-zAngle p q (d.h i))/
        (1-c^2*(1-zAngle p q (d.h i))))):ℝ):ℂ) •
      (fProjC p q (d.h i) (d.r i)+wProjC p q (d.h i) (d.r i)) := by
  let V := planeFrame d i
  let x : ℝ := c^2*(1-zAngle p q (d.h i)) /
    (1-c^2*(1-zAngle p q (d.h i)))
  have hFI := actual_F_core_inverse_local hN p q hp hq hqp hpq1
    c hc hc1 F W hF hW hComp d i hdeg
  have hWI := actual_W_core_inverse_local hN p q hp hq hqp hpq1
    c hc hc1 F W hF hW hComp d i hdeg
  change Vᴴ*(ambientBonusDensity c F W)*V =
    (((1-c^2)*x:ℝ):ℂ) •
      (fProjC p q (d.h i) (d.r i)+wProjC p q (d.h i) (d.r i))
  unfold ambientBonusDensity
  dsimp only [frameProjection]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul]
  rw [hFI, hWI]
  change ((1-c^2:ℝ):ℂ) •
      ((x:ℂ) • fProjC p q (d.h i) (d.r i) +
        (x:ℂ) • wProjC p q (d.h i) (d.r i)) =
    (((1-c^2)*x:ℝ):ℂ) •
      (fProjC p q (d.h i) (d.r i)+wProjC p q (d.h i) (d.r i))
  rw [Complex.ofReal_mul]
  module


theorem actual_bonus_plane_mass {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hpq1 : p + q = 1) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    rTr (repeatedHelper N p q*planeProjection d i*
      ambientBonusDensity c F W) =
      ((1-c^2)*(c^2*(1-zAngle p q (d.h i))/
        (1-c^2*(1-zAngle p q (d.h i))))) *
      ((p*q/C149.DRE43LocalMatrixDraft.hZero p q (d.h i) +
        p*q/C149.DRE43LocalMatrixDraft.hOne p q (d.h i))/(N:ℝ)) := by
  let V := planeFrame d i
  have hComm : repeatedHelper N p q*(V*Vᴴ)=
      (V*Vᴴ)*repeatedHelper N p q := by
    rw [planeFrame_projection]
    exact repeatedHelper_commutes_plane d p q hp.le hq.le i
  rw [← planeFrame_projection d i]
  rw [plane_trace_transport (repeatedHelper N p q)
    (ambientBonusDensity c F W) V (planeFrame_gram d i) hComm]
  rw [planeFrame_tau d i p q]
  rw [actual_bonus_compression hN p q hp hq hqp hpq1 c hc hc1
    F W hF hW hComp d i hdeg]
  rw [Matrix.mul_smul, ← real_smul_eq_complex_smul, rTr_smul,
    Matrix.mul_add, rTr_add]
  rw [local_F_mass N hN p q (d.h i) (d.r i) hp.le hq.le,
    local_W_mass N hN p q (d.h i) (d.r i) hp.le hq.le]
  ring




end C149.DRE43LocalPhysicalBonus
