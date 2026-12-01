/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.EndpointBonusZero
public import LeanPool.C149.C149.DRE43PlaneObjective

/-! C149/C003-B DRE43 exact physical zero-W and two-W plane objective values, including lambda=a
endpoint. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.EndpointPlaneObjective
open C149.EndpointPlaneProjectors C149.EndpointBonusZero
open C149.HelperPlaneRank C149.HelperPlaneWhitening
open C149.DRE43AmbientBonus C149.DRE43PlaneObjective
open C149.ProjectionPlaneInterface C149.TwoEigenvalueGeometricWrapper
open C003B.BlockGap

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem planeObjective_of_local_projectors
    (tau E : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (c alpha beta lambda m : ℝ)
    (hMass : rTr (tau * E) = m)
    (hZeroF : E * (F * Fᴴ) = 0) (hFullW : E * (W * Wᴴ) = E)
    (hBonus : E * ambientBonusDensity c F W = 0) :
    planeObjective tau E c alpha beta lambda F W =
      alpha*(1-c^2-lambda)*m := by
  have hF : tau*E*(F*Fᴴ)=0 := by
    calc tau*E*(F*Fᴴ)=tau*(E*(F*Fᴴ)) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hZeroF,Matrix.mul_zero]
  have hW : tau*E*(W*Wᴴ)=tau*E := by
    calc tau*E*(W*Wᴴ)=tau*(E*(W*Wᴴ)) := by rw [Matrix.mul_assoc]
      _ = tau*E := by rw [hFullW]
  have hB : tau*E*ambientBonusDensity c F W=0 := by
    calc
      tau*E*ambientBonusDensity c F W=tau*(E*ambientBonusDensity c F W) := by
        rw [Matrix.mul_assoc]
      _ = 0 := by rw [hBonus,Matrix.mul_zero]
  unfold planeObjective objectiveDensity
  simp only [Matrix.mul_add,Matrix.mul_smul,rTr_add,rTr_smul,
    frameProjection,hF,hW,hB,hMass]
  simp [rTr]

omit [DecidableEq I] [DecidableEq J] in
theorem planeObjective_of_local_projectors_F
    (tau E : Matrix k k ℂ) (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (c alpha beta lambda m : ℝ)
    (hMass : rTr (tau * E) = m)
    (hFullF : E * (F * Fᴴ) = E) (hZeroW : E * (W * Wᴴ) = 0)
    (hBonus : E * ambientBonusDensity c F W = 0) :
    planeObjective tau E c alpha beta lambda F W =
      beta*(1-c^2-lambda)*m := by
  have hF : tau*E*(F*Fᴴ)=tau*E := by
    calc tau*E*(F*Fᴴ)=tau*(E*(F*Fᴴ)) := by rw [Matrix.mul_assoc]
      _ = tau*E := by rw [hFullF]
  have hW : tau*E*(W*Wᴴ)=0 := by
    calc tau*E*(W*Wᴴ)=tau*(E*(W*Wᴴ)) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hZeroW,Matrix.mul_zero]
  have hB : tau*E*ambientBonusDensity c F W=0 := by
    calc
      tau*E*ambientBonusDensity c F W=tau*(E*ambientBonusDensity c F W) := by
        rw [Matrix.mul_assoc]
      _ = 0 := by rw [hBonus,Matrix.mul_zero]
  unfold planeObjective objectiveDensity
  simp only [Matrix.mul_add,Matrix.mul_smul,rTr_add,rTr_smul,
    frameProjection,hF,hW,hB,hMass]
  simp [rTr]


/-- The literal degree-zero physical plane has no W mass or inverse-dual bonus. -/
theorem actual_zero_plane_objective {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq1 : p + q = 1)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hd : degree d i = 0)
    (c alpha beta lambda : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    planeObjective (repeatedHelper N p q) (planeProjection d i)
      c alpha beta lambda F W = beta*(1-c^2-lambda)/(N:ℝ) := by
  let E := planeProjection d i
  have hproj := zero_plane_projectors hN p q hp hq F W hF hW hComp d i hd
  have hbonus : E*ambientBonusDensity c F W=0 :=
    ambient_bonus_local_zero E F W hF hW c hc hc1
      (Or.inr ⟨hproj.2,hproj.1⟩)
  have hmass : rTr (repeatedHelper N p q*E)=1/(N:ℝ) :=
    actual_plane_mass d p q hpq1 i
  have hval := planeObjective_of_local_projectors_F
    (repeatedHelper N p q) E F W c alpha beta lambda (1/(N:ℝ))
    hmass hproj.2 hproj.1 hbonus
  simpa [E, div_eq_mul_inv, mul_assoc] using hval

/-- The literal degree-two physical plane has no F mass or inverse-dual bonus. -/
theorem actual_two_plane_objective {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq1 : p + q = 1)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hd : degree d i = 2)
    (c alpha beta lambda : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    planeObjective (repeatedHelper N p q) (planeProjection d i)
      c alpha beta lambda F W = alpha*(1-c^2-lambda)/(N:ℝ) := by
  let E := planeProjection d i
  have hproj := two_plane_projectors hN p q hp hq F W hF hW hComp d i hd
  have hbonus : E*ambientBonusDensity c F W=0 :=
    ambient_bonus_local_zero E F W hF hW c hc hc1
      (Or.inl ⟨hproj.1,hproj.2⟩)
  have hmass : rTr (repeatedHelper N p q*E)=1/(N:ℝ) :=
    actual_plane_mass d p q hpq1 i
  have hval := planeObjective_of_local_projectors
    (repeatedHelper N p q) E F W c alpha beta lambda (1/(N:ℝ))
    hmass hproj.1 hproj.2 hbonus
  simpa [E, div_eq_mul_inv, mul_assoc] using hval

end C149.EndpointPlaneObjective
