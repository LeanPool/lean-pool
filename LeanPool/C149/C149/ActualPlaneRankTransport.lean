/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ActualPlaneRangeRank

/-! Whitening transports the ranks of the restricted projectors to the actual planes. -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.ActualPlaneRankTransport
open C149.HelperPlaneWhitening C149.HelperPlaneRank
open C149.HelperPlaneInvariance C149.ActualPlaneRangeRank
open C149.ProjectionPlaneInterface C149.TwoEigenvalueGeometricWrapper
open C149.PhysicalHS
open C003B.BlockGap

variable {k I : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I]

theorem frameProjection_range (V : Matrix k I ℂ) (hV : Vᴴ * V = 1) :
    matRange (V * Vᴴ) = matRange V := by
  apply le_antisymm
  · exact range_mul_le V Vᴴ
  · have hVV : (V * Vᴴ) * V = V := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    calc
      matRange V = matRange ((V * Vᴴ) * V) := by rw [hVV]
      _ ≤ matRange (V * Vᴴ) := range_mul_le (V * Vᴴ) V

/-- Transport the actual restricted projector rank through a whitening
isomorphism commuting with the physical plane. -/
theorem framePlane_rank_transport {J : Type*} [Fintype J] [DecidableEq J]
    (E B P : Matrix k k ℂ) (V : Matrix k J ℂ)
    (hV : Vᴴ * V = 1) (hB : IsUnit B) (hComm : B⁻¹ * E = E * B⁻¹)
    (hRange : matRange V = matRange (B⁻¹ * P)) :
    (E * (V * Vᴴ)).rank = (E * P).rank := by
  have hr : matRange (E * (V * Vᴴ)) = matRange (E * (B⁻¹ * P)) :=
    matRange_left_mul_eq E (V * Vᴴ) (B⁻¹ * P)
      ((frameProjection_range V hV).trans hRange)
  have hBdet : IsUnit (B⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_nonsing_inv_iff.mpr hB)
  calc
    (E * (V * Vᴴ)).rank = (E * (B⁻¹ * P)).rank := rank_eq_of_matRange _ _ hr
    _ = (B⁻¹ * (E * P)).rank := by
      rw [← Matrix.mul_assoc, ← hComm, Matrix.mul_assoc]
    _ = (E * P).rank := Matrix.rank_mul_eq_right_of_isUnit_det (B⁻¹) (E * P) hBdet

theorem actual_W_plane_rank {N : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ) (hW : Wᴴ * W = 1)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) :
    ((planeProjection d i) * (W * Wᴴ)).rank = degree d i := by
  let tau := repeatedHelper N p q
  let B := fixedHelperRoot tau
  let P := whitenedProjection tau W
  have hTau := repeatedHelper_posDef N hN p q hp hq
  have hB : IsUnit B := (fixedHelperRoot_posDef hTau).isUnit
  have hComm : B⁻¹ * planeProjection d i = planeProjection d i * B⁻¹ :=
    inv_commutes B (planeProjection d i) hB
      (actualRoot_commutes_plane d p q hp.le hq.le i)
  have hRange : matRange W = matRange (B⁻¹ * P) := actual_W_range tau W hTau hW
  have ht := framePlane_rank_transport (planeProjection d i) B P W hW hB hComm hRange
  have hEP : (planeProjection d i * P).rank = (P * planeProjection d i).rank := by
    rw [show P * planeProjection d i = planeProjection d i * P from
      P_commutes_planeProjection d i]
  exact ht.trans (hEP.trans
    (actual_plane_P_rank d (whitenedProjection_orthogonal tau W hTau hW).2 i))

/-- Complementary whitened rank on the actual two-dimensional plane. -/
theorem plane_complement_rank {N : ℕ}
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (d : PairedNormalForm P) (hP : P * P = P) (i : Fin N) :
    ((1 - P) * planeProjection d i).rank = 2 - degree d i := by
  let E := planeProjection d i
  have hComm : (1 - P) * E = E * (1 - P) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [P_commutes_planeProjection d i]
  have hComplement : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; abel
  have hId : ((1 - P) * E) * ((1 - P) * E) = (1 - P) * E := by
    calc
      _ = (1 - P) * (E * (1 - P)) * E := by simp only [Matrix.mul_assoc]
      _ = ((1 - P) * (1 - P)) * (E * E) := by rw [← hComm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hComplement, planeProjection_idempotent]
  have hTr : rTr ((1 - P) * E) = (2 : ℝ) - (degree d i : ℝ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, rTr_sub,
      planeProjection_trace d i, plane_P_trace d i]
  have hrReal : (((1 - P) * E).rank : ℝ) = (2 : ℝ) - (degree d i : ℝ) := by
    rw [idempotent_trace_rank _ hId] at hTr
    exact hTr
  have hd := degree_le_two d i
  exact_mod_cast hrReal

theorem actual_F_plane_rank {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) :
    ((planeProjection d i) * (F * Fᴴ)).rank = 2 - degree d i := by
  let tau := repeatedHelper N p q
  let B := fixedHelperRoot tau
  let P := whitenedProjection tau W
  have hTau := repeatedHelper_posDef N hN p q hp hq
  have hB : IsUnit B := (fixedHelperRoot_posDef hTau).isUnit
  have hComm : B⁻¹ * planeProjection d i = planeProjection d i * B⁻¹ :=
    inv_commutes B (planeProjection d i) hB
      (actualRoot_commutes_plane d p q hp.le hq.le i)
  have hRange : matRange F = matRange (B⁻¹ * (1 - P)) :=
    actual_F_range tau F W hTau hW hComp
  have ht := framePlane_rank_transport (planeProjection d i) B (1 - P) F hF hB hComm hRange
  have hEP : (planeProjection d i * (1 - P)).rank = ((1 - P) * planeProjection d i).rank := by
    have hc : (1 - P) * planeProjection d i = planeProjection d i * (1 - P) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      rw [P_commutes_planeProjection d i]
    rw [hc]
  exact ht.trans (hEP.trans
    (plane_complement_rank d (whitenedProjection_orthogonal tau W hTau hW).2 i))

end C149.ActualPlaneRankTransport
