/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.EndpointPlaneProjectors
public import LeanPool.C149.C149.LocalPhysicalBonus
public import LeanPool.C149.C149.DRE43PlaneObjective

/-! C149/C003-B DRE43 local inverse-dual bonus vanishing only under endpoint projector
saturation. No unconditional bonus monotonicity. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.EndpointBonusZero
open C149.EndpointPlaneProjectors C149.HelperPlaneRank
open C149.HelperPlaneWhitening C149.ProjectionPlaneInterface
open C149.TwoEigenvalueGeometricWrapper C149.DRE43AmbientBonus
open C149.DRE43LocalPhysicalBonus C003B.BlockGap

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem inverse_core_local_zero (E T : Matrix k k ℂ) (s : ℝ)
    (hET : E * T = 0) (hu : IsUnit ((1 : Matrix k k ℂ) - s • T)) :
    E*(((1 : Matrix k k ℂ)-s • T)⁻¹-1)=0 := by
  let C : Matrix k k ℂ := 1-s • T
  have hC : E*C=E := by
    dsimp [C]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hET, smul_zero, sub_zero]
  have hCI : C*C⁻¹=1 := Matrix.mul_nonsing_inv C
    ((Matrix.isUnit_iff_isUnit_det C).mp hu)
  have hInv : E*C⁻¹=E := by
    calc
      E*C⁻¹=(E*C)*C⁻¹ := by rw [hC]
      _ = E*(C*C⁻¹) := by rw [Matrix.mul_assoc]
      _ = E := by rw [hCI, Matrix.mul_one]
  change E*(C⁻¹-1)=0
  rw [Matrix.mul_sub,hInv,Matrix.mul_one,sub_self]



omit [DecidableEq k] in
theorem endpoint_triple_zero (E PF PW : Matrix k k ℂ)
    (h : (E * PF = 0 ∧ E * PW = E) ∨ (E * PF = E ∧ E * PW = 0)) :
    E*(PF*PW*PF)=0 ∧ E*(PW*PF*PW)=0 := by
  rcases h with ⟨hPF,hPW⟩ | ⟨hPF,hPW⟩
  · constructor
    · calc
        E*(PF*PW*PF)=(E*PF)*(PW*PF) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPF,Matrix.zero_mul]
    · calc
        E*(PW*PF*PW)=(E*PW)*(PF*PW) := by simp only [Matrix.mul_assoc]
        _ = E*(PF*PW) := by rw [hPW]
        _ = 0 := by rw [← Matrix.mul_assoc,hPF,Matrix.zero_mul]
  · constructor
    · calc
        E*(PF*PW*PF)=(E*PF)*(PW*PF) := by simp only [Matrix.mul_assoc]
        _ = E*(PW*PF) := by rw [hPF]
        _ = 0 := by rw [← Matrix.mul_assoc,hPW,Matrix.zero_mul]
    · calc
        E*(PW*PF*PW)=(E*PW)*(PF*PW) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPW,Matrix.zero_mul]

theorem ambient_bonus_local_zero (E : Matrix k k ℂ)
    (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (h : (E * (F * Fᴴ) = 0 ∧ E * (W * Wᴴ) = E) ∨
      (E * (F * Fᴴ) = E ∧ E * (W * Wᴴ) = 0)) :
    E*ambientBonusDensity c F W=0 := by
  let PF := F*Fᴴ
  let PW := W*Wᴴ
  have hz := endpoint_triple_zero E PF PW h
  have huF : IsUnit ((1 : Matrix k k ℂ)-c^2 • (PF*PW*PF)) :=
    triple_core_isUnit F W hF hW c hc hc1
  have huW : IsUnit ((1 : Matrix k k ℂ)-c^2 • (PW*PF*PW)) :=
    triple_core_isUnit W F hW hF c hc hc1
  have h₀ := inverse_core_local_zero E (PF*PW*PF) (c^2) hz.1 huF
  have h₁ := inverse_core_local_zero E (PW*PF*PW) (c^2) hz.2 huW
  have hmain : E*((1-c^2) •
      ((((1 : Matrix k k ℂ)-c^2 • (PF*PW*PF))⁻¹-1) +
       (((1 : Matrix k k ℂ)-c^2 • (PW*PF*PW))⁻¹-1)))=0 := by
    rw [Matrix.mul_smul,Matrix.mul_add,h₀,h₁,zero_add,smul_zero]
  simpa only [ambientBonusDensity, frameProjection, PF, PW] using hmain


end C149.EndpointBonusZero
