/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalPhysicalMass

/-! Exact squared overlap of the genuine physical
degree-one W/F projectors, with no phase or endpoint restriction. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43LocalPhysicalOverlap
open C149.DRE43LocalPlaneFrame C149.DRE43LocalComplexCandidate
open C149.DRE43LocalCandidate C149.DRE43LocalPhysicalProjector
open C149.DRE43LocalRangeTransport
open C149.HelperPlaneRank C149.HelperPlaneWhitening
open C149.ProjectionPlaneInterface C149.TwoEigenvalueGeometricWrapper
open C149.ActualPlaneProjectors

theorem wProjC_fProjC_wProjC (p q t r : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : r ^ 2 = t * (1 - t))
    (h0 : C149.DRE43LocalMatrixDraft.hZero p q t ≠ 0)
    (h1 : C149.DRE43LocalMatrixDraft.hOne p q t ≠ 0) :
    wProjC p q t r*fProjC p q t r*wProjC p q t r =
      (((1-zAngle p q t):ℝ):ℂ) • wProjC p q t r := by
  have h := congrArg lift (wProj_fProj_wProj p q t r hp hq hr h0 h1)
  simpa only [lift_mul, lift_smul, wProjC, fProjC] using h

theorem fProjC_wProjC_fProjC (p q t r : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : r ^ 2 = t * (1 - t))
    (h0 : C149.DRE43LocalMatrixDraft.hZero p q t ≠ 0)
    (h1 : C149.DRE43LocalMatrixDraft.hOne p q t ≠ 0) :
    fProjC p q t r*wProjC p q t r*fProjC p q t r =
      (((1-zAngle p q t):ℝ):ℂ) • fProjC p q t r := by
  have h := congrArg lift (fProj_wProj_fProj p q t r hp hq hr h0 h1)
  simpa only [lift_mul, lift_smul, wProjC, fProjC] using h

theorem actual_WFW_overlap {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    (planeFrame d i)ᴴ*((W*Wᴴ)*(F*Fᴴ)*(W*Wᴴ))*planeFrame d i =
      (((1-zAngle p q (d.h i)):ℝ):ℂ) •
        ((planeFrame d i)ᴴ*(W*Wᴴ)*planeFrame d i) := by
  let V := planeFrame d i
  let PW := W*Wᴴ
  let PF := F*Fᴴ
  have ht0 := (d.high_mem i).1
  have ht1 := (d.high_mem i).2
  have hr := d.coupling_square i
  have h0 : C149.DRE43LocalMatrixDraft.hZero p q (d.h i)≠0 :=
    (local_hZero_pos p q (d.h i) hp hq hqp ht0).ne'
  have h1 : C149.DRE43LocalMatrixDraft.hOne p q (d.h i)≠0 :=
    (local_hOne_pos p q (d.h i) hp hq hqp ht1).ne'
  have hV := planeFrame_gram d i
  have hCommW : PW*(V*Vᴴ)=(V*Vᴴ)*PW := by
    rw [planeFrame_projection]
    exact (actual_W_plane_projector_commutes hN p q hp hq W hW d i).symm
  have hCommF : PF*(V*Vᴴ)=(V*Vᴴ)*PF := by
    rw [planeFrame_projection]
    exact (actual_F_plane_projector_commutes hN p q hp hq F W hF hW hComp d i).symm
  have hfirst := compression_mul V PW PF hV hCommF
  have hsecond := compression_mul V (PW*PF) PW hV hCommW
  change Vᴴ*(PW*PF*PW)*V =
    (((1-zAngle p q (d.h i)):ℝ):ℂ) • (Vᴴ*PW*V)
  calc
    Vᴴ*(PW*PF*PW)*V =
        (Vᴴ*(PW*PF)*V)*(Vᴴ*PW*V) := hsecond
    _ = ((Vᴴ*PW*V)*(Vᴴ*PF*V))*(Vᴴ*PW*V) := by rw [hfirst]
    _ = _ := by
      rw [compressed_W_projector_eq hN p q hp hq hqp W hW d i hdeg,
        compressed_F_projector_eq hN p q hp hq hqp F W hF hW hComp d i hdeg]
      exact wProjC_fProjC_wProjC p q (d.h i) (d.r i)
        hp.le hq.le hr h0 h1

theorem actual_FWF_overlap {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    (planeFrame d i)ᴴ*((F*Fᴴ)*(W*Wᴴ)*(F*Fᴴ))*planeFrame d i =
      (((1-zAngle p q (d.h i)):ℝ):ℂ) •
        ((planeFrame d i)ᴴ*(F*Fᴴ)*planeFrame d i) := by
  let V := planeFrame d i
  let PW := W*Wᴴ
  let PF := F*Fᴴ
  have ht0 := (d.high_mem i).1
  have ht1 := (d.high_mem i).2
  have hr := d.coupling_square i
  have h0 : C149.DRE43LocalMatrixDraft.hZero p q (d.h i)≠0 :=
    (local_hZero_pos p q (d.h i) hp hq hqp ht0).ne'
  have h1 : C149.DRE43LocalMatrixDraft.hOne p q (d.h i)≠0 :=
    (local_hOne_pos p q (d.h i) hp hq hqp ht1).ne'
  have hV := planeFrame_gram d i
  have hCommW : PW*(V*Vᴴ)=(V*Vᴴ)*PW := by
    rw [planeFrame_projection]
    exact (actual_W_plane_projector_commutes hN p q hp hq W hW d i).symm
  have hCommF : PF*(V*Vᴴ)=(V*Vᴴ)*PF := by
    rw [planeFrame_projection]
    exact (actual_F_plane_projector_commutes hN p q hp hq F W hF hW hComp d i).symm
  have hfirst := compression_mul V PF PW hV hCommW
  have hsecond := compression_mul V (PF*PW) PF hV hCommF
  change Vᴴ*(PF*PW*PF)*V =
    (((1-zAngle p q (d.h i)):ℝ):ℂ) • (Vᴴ*PF*V)
  calc
    Vᴴ*(PF*PW*PF)*V =
        (Vᴴ*(PF*PW)*V)*(Vᴴ*PF*V) := hsecond
    _ = ((Vᴴ*PF*V)*(Vᴴ*PW*V))*(Vᴴ*PF*V) := by rw [hfirst]
    _ = _ := by
      rw [compressed_F_projector_eq hN p q hp hq hqp F W hF hW hComp d i hdeg,
        compressed_W_projector_eq hN p q hp hq hqp W hW d i hdeg]
      exact fProjC_wProjC_fProjC p q (d.h i) (d.r i)
        hp.le hq.le hr h0 h1

end C149.DRE43LocalPhysicalOverlap
