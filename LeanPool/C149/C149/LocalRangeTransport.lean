/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalCompressedInverse
public import LeanPool.C149.C149.ActualPlaneRankTransport

/-! Transport actual global ranges through a reducing
isometric two-column plane frame. -/

@[expose] public section


noncomputable section
open Matrix

namespace C149.DRE43LocalRangeTransport
open C149.DRE43LocalPlaneFrame C149.HelperPlaneWhitening
open C149.DRE43LocalCompressedInverse
open C149.HelperPlaneRank C149.HelperPlaneInvariance
open C149.ProjectionPlaneInterface C149.TwoEigenvalueGeometricWrapper
open C149.PhysicalHS C149.ActualPlaneProjectors
open C149.ActualPlaneRangeRank
open scoped MatrixOrder ComplexOrder

variable {k j : Type*} [Fintype k] [DecidableEq k]
  [Fintype j] [DecidableEq j]

theorem compression_range_eq_left (V : Matrix k j ℂ) (A : Matrix k k ℂ)
    (hV : Vᴴ * V = 1) (hComm : A * (V * Vᴴ) = (V * Vᴴ) * A) :
    matRange (Vᴴ * A * V) = matRange (Vᴴ * A) := by
  apply le_antisymm
  · exact range_mul_le (Vᴴ * A) V
  · have hVE : Vᴴ * (V * Vᴴ) = Vᴴ := by
      rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
    have hAV : Vᴴ * A = (Vᴴ * A * V) * Vᴴ := by
      calc
        Vᴴ * A = (Vᴴ * (V * Vᴴ)) * A := by rw [hVE]
        _ = Vᴴ * ((V * Vᴴ) * A) := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (A * (V * Vᴴ)) := by rw [hComm]
        _ = (Vᴴ * A * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    calc
      matRange (Vᴴ * A) = matRange ((Vᴴ * A * V) * Vᴴ) :=
        congrArg matRange hAV
      _ ≤ matRange (Vᴴ * A * V) := range_mul_le _ _

omit [DecidableEq k] in
theorem compression_mul (V : Matrix k j ℂ) (A B : Matrix k k ℂ)
    (hV : Vᴴ * V = 1) (hCommB : B * (V * Vᴴ) = (V * Vᴴ) * B) :
    Vᴴ * (A * B) * V = (Vᴴ * A * V) * (Vᴴ * B * V) := by
  have hEV : (V * Vᴴ) * V = V := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hBV : (V * Vᴴ) * (B * V) = B * V := by
    calc
      (V * Vᴴ) * (B * V) = (B * (V * Vᴴ)) * V := by rw [hCommB]; simp only [Matrix.mul_assoc]
      _ = B * V := by rw [Matrix.mul_assoc, hEV]
  calc
    Vᴴ * (A * B) * V = Vᴴ * A * (B * V) := by simp only [Matrix.mul_assoc]
    _ = Vᴴ * A * ((V * Vᴴ) * (B * V)) := by rw [hBV]
    _ = (Vᴴ * A * V) * (Vᴴ * B * V) := by simp only [Matrix.mul_assoc]

omit [DecidableEq k] [Fintype j] [DecidableEq j] in
theorem matRange_left_mul_eq_rect {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E : Matrix j k ℂ) (A : Matrix k a ℂ) (B : Matrix k b ℂ)
    (h : matRange A = matRange B) : matRange (E * A) = matRange (E * B) :=
  matRange_left_mul_eq_of_range_eq E A B h

theorem compressed_range_eq_of_global_range (V : Matrix k j ℂ)
    (A B : Matrix k k ℂ) (hV : Vᴴ * V = 1)
    (hCommA : A * (V * Vᴴ) = (V * Vᴴ) * A)
    (hCommB : B * (V * Vᴴ) = (V * Vᴴ) * B)
    (hr : matRange A = matRange B) :
    matRange (Vᴴ * A * V) = matRange (Vᴴ * B * V) := by
  calc
    matRange (Vᴴ * A * V) = matRange (Vᴴ * A) :=
      compression_range_eq_left V A hV hCommA
    _ = matRange (Vᴴ * B) := matRange_left_mul_eq_rect Vᴴ A B hr
    _ = matRange (Vᴴ * B * V) :=
      (compression_range_eq_left V B hV hCommB).symm

theorem actual_W_compressed_range {N : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ) (hW : Wᴴ * W = 1)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    matRange ((planeFrame d i)ᴴ * (W * Wᴴ) * planeFrame d i) =
      matRange ((rootMatC N p q)⁻¹ * pMatC (d.h i) (d.r i)) := by
  let tau := repeatedHelper N p q
  let B := fixedHelperRoot tau
  let P := whitenedProjection tau W
  let V := planeFrame d i
  have hTau := repeatedHelper_posDef N hN p q hp hq
  have hB : IsUnit B := (fixedHelperRoot_posDef hTau).isUnit
  have hV := planeFrame_gram d i
  have hE : V * Vᴴ = planeProjection d i := planeFrame_projection d i
  have hCommW : (W * Wᴴ) * (V * Vᴴ) = (V * Vᴴ) * (W * Wᴴ) := by
    rw [hE]
    exact (actual_W_plane_projector_commutes hN p q hp hq W hW d i).symm
  have hCommP : P * (V * Vᴴ) = (V * Vᴴ) * P := by
    rw [hE]
    exact P_commutes_planeProjection d i
  have hCommBi : B⁻¹ * (V * Vᴴ) = (V * Vᴴ) * B⁻¹ := by
    rw [hE]
    exact inv_commutes B (planeProjection d i) hB
      (actualRoot_commutes_plane d p q hp.le hq.le i)
  have hCommBP : (B⁻¹ * P) * (V * Vᴴ) = (V * Vᴴ) * (B⁻¹ * P) := by
    calc
      (B⁻¹ * P) * (V * Vᴴ) = B⁻¹ * ((V * Vᴴ) * P) := by
        rw [← hCommP]
        simp only [Matrix.mul_assoc]
      _ = (V * Vᴴ) * (B⁻¹ * P) := by
        rw [← Matrix.mul_assoc, hCommBi]
        simp only [Matrix.mul_assoc]
  have hr : matRange (W * Wᴴ) = matRange (B⁻¹ * P) :=
    (C149.ActualPlaneRankTransport.frameProjection_range W hW).trans
      (actual_W_range tau W hTau hW)
  have hcompressed := compressed_range_eq_of_global_range V (W * Wᴴ) (B⁻¹ * P)
    hV hCommW hCommBP hr
  have hprod : Vᴴ * (B⁻¹ * P) * V = (Vᴴ * B⁻¹ * V) * (Vᴴ * P * V) :=
    compression_mul V B⁻¹ P hV hCommP
  rw [hprod, actual_plane_inverse_root hN p q hp hq d i,
    planeFrame_P d i hdeg] at hcompressed
  exact hcompressed

theorem actual_F_compressed_range {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    matRange ((planeFrame d i)ᴴ * (F * Fᴴ) * planeFrame d i) =
      matRange ((rootMatC N p q)⁻¹ * (1 - pMatC (d.h i) (d.r i))) := by
  let tau := repeatedHelper N p q
  let B := fixedHelperRoot tau
  let P := whitenedProjection tau W
  let V := planeFrame d i
  have hTau := repeatedHelper_posDef N hN p q hp hq
  have hB : IsUnit B := (fixedHelperRoot_posDef hTau).isUnit
  have hV := planeFrame_gram d i
  have hE : V * Vᴴ = planeProjection d i := planeFrame_projection d i
  have hCommF : (F * Fᴴ) * (V * Vᴴ) = (V * Vᴴ) * (F * Fᴴ) := by
    rw [hE]
    exact (actual_F_plane_projector_commutes hN p q hp hq F W hF hW hComp d i).symm
  have hCommP : P * (V * Vᴴ) = (V * Vᴴ) * P := by
    rw [hE]
    exact P_commutes_planeProjection d i
  have hCommPc : (1 - P) * (V * Vᴴ) = (V * Vᴴ) * (1 - P) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [hCommP]
  have hCommBi : B⁻¹ * (V * Vᴴ) = (V * Vᴴ) * B⁻¹ := by
    rw [hE]
    exact inv_commutes B (planeProjection d i) hB
      (actualRoot_commutes_plane d p q hp.le hq.le i)
  have hCommBP : (B⁻¹ * (1 - P)) * (V * Vᴴ) = (V * Vᴴ) * (B⁻¹ * (1 - P)) := by
    calc
      (B⁻¹ * (1 - P)) * (V * Vᴴ) = B⁻¹ * ((V * Vᴴ) * (1 - P)) := by
        rw [← hCommPc]; simp only [Matrix.mul_assoc]
      _ = (V * Vᴴ) * (B⁻¹ * (1 - P)) := by
        rw [← Matrix.mul_assoc, hCommBi]; simp only [Matrix.mul_assoc]
  have hr : matRange (F * Fᴴ) = matRange (B⁻¹ * (1 - P)) :=
    (C149.ActualPlaneRankTransport.frameProjection_range F hF).trans
      (actual_F_range tau F W hTau hW hComp)
  have hcompressed := compressed_range_eq_of_global_range V (F * Fᴴ) (B⁻¹ * (1 - P))
    hV hCommF hCommBP hr
  have hprod : Vᴴ * (B⁻¹ * (1 - P)) * V = (Vᴴ * B⁻¹ * V) * (Vᴴ * (1 - P) * V) :=
    compression_mul V B⁻¹ (1 - P) hV hCommPc
  rw [hprod, actual_plane_inverse_root hN p q hp hq d i,
    planeFrame_complement d i hdeg] at hcompressed
  exact hcompressed

end C149.DRE43LocalRangeTransport
