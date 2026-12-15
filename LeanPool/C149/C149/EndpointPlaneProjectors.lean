/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.EndpointProjectorRank
public import LeanPool.C149.C149.ActualPlaneProjectors

/-! C149/C003-B DRE43 actual full F/W projectors on degree-zero and degree-two physical planes.
Arbitrary complex frames. -/

@[expose] public section


noncomputable section
open Matrix

namespace C149.EndpointPlaneProjectors
open C149.HelperPlaneRank C149.HelperPlaneWhitening
open C149.ActualPlaneRankTransport C149.ActualPlaneProjectors
open C149.EndpointProjectorRank C149.ProjectionPlaneInterface
open C149.TwoEigenvalueGeometricWrapper

variable {k I : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I]

omit [Fintype k] [DecidableEq k] [DecidableEq I] in
theorem frameProjection_hermitian (V : Matrix k I ℂ) :
    (V*Vᴴ).IsHermitian := by
  change (V*Vᴴ)ᴴ = V*Vᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

omit [DecidableEq k] in
theorem frameProjection_idempotent (V : Matrix k I ℂ) (hV : Vᴴ * V = 1) :
    (V*Vᴴ)*(V*Vᴴ)=V*Vᴴ := by
  calc
    (V*Vᴴ)*(V*Vᴴ)=V*(Vᴴ*V)*Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V*Vᴴ := by rw [hV,Matrix.mul_one]

theorem zero_plane_projectors {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hd : degree d i = 0) :
    planeProjection d i*(W*Wᴴ)=0 ∧
      planeProjection d i*(F*Fᴴ)=planeProjection d i := by
  let E := planeProjection d i
  have hE := planeProjection_idempotent d i
  have hEh := planeProjection_hermitian d i
  have hWr : (E*(W*Wᴴ)).rank=0 := by
    simpa only [E,hd] using actual_W_plane_rank hN p q hp hq W hW d i
  have hFr : (E*(F*Fᴴ)).rank=E.rank := by
    rw [actual_F_plane_rank hN p q hp hq F W hF hW hComp d i,
      planeProjection_rank d i,hd]
  constructor
  · exact eq_zero_of_rank_zero _ hWr
  · exact eq_of_rank_eq E (F*Fᴴ) hEh (frameProjection_hermitian F)
      hE (frameProjection_idempotent F hF)
      (actual_F_plane_projector_commutes hN p q hp hq F W hF hW hComp d i) hFr

theorem two_plane_projectors {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hd : degree d i = 2) :
    planeProjection d i*(F*Fᴴ)=0 ∧
      planeProjection d i*(W*Wᴴ)=planeProjection d i := by
  let E := planeProjection d i
  have hE := planeProjection_idempotent d i
  have hEh := planeProjection_hermitian d i
  have hFr : (E*(F*Fᴴ)).rank=0 := by
    simpa only [E,hd] using actual_F_plane_rank hN p q hp hq F W hF hW hComp d i
  have hWr : (E*(W*Wᴴ)).rank=E.rank := by
    rw [actual_W_plane_rank hN p q hp hq W hW d i,
      planeProjection_rank d i,hd]
  constructor
  · exact eq_zero_of_rank_zero _ hFr
  · exact eq_of_rank_eq E (W*Wᴴ) hEh (frameProjection_hermitian W)
      hE (frameProjection_idempotent W hW)
      (actual_W_plane_projector_commutes hN p q hp hq W hW d i) hWr

end C149.EndpointPlaneProjectors
