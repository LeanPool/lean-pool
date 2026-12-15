/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalPhysicalBonus
public import LeanPool.C149.C149.DRE43PlaneObjective

/-! Exact native DRE43 objective of a genuine degree-one
physical plane, before any rank-envelope or optimizer assertion. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43LocalPhysicalObjective
open C003B.BlockGap
open C149.DRE43LocalCandidate C149.DRE43LocalMatrixDraft
open C149.DRE43LocalPhysicalMass C149.DRE43LocalPhysicalBonus
open C149.DRE43PlaneObjective C149.DRE43AmbientBonus
open C149.HelperPlaneWhitening C149.HelperPlaneRank
open C149.ProjectionPlaneInterface C149.TwoEigenvalueGeometricWrapper

theorem actual_plane_objective_raw {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hpq1 : p + q = 1) (c alpha beta lambda : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    planeObjective (repeatedHelper N p q) (planeProjection d i)
      c alpha beta lambda F W =
      (beta*(1-c^2-lambda)*(p*q/hZero p q (d.h i))+
        alpha*(1-c^2-lambda)*(p*q/hOne p q (d.h i))+
        alpha*((1-c^2)*(c^2*(1-zAngle p q (d.h i))/
          (1-c^2*(1-zAngle p q (d.h i)))))*
          (p*q/hZero p q (d.h i)+p*q/hOne p q (d.h i)))/(N:ℝ) := by
  rw [planeObjective, objectiveDensity]
  simp only [Matrix.mul_add, rTr_add, Matrix.mul_smul, rTr_smul,
    frameProjection]
  rw [actual_F_plane_mass hN p q hp hq hqp F W hF hW hComp d i hdeg,
    actual_W_plane_mass hN p q hp hq hqp W hW d i hdeg,
    actual_bonus_plane_mass hN p q hp hq hqp hpq1 c hc hc1
      F W hF hW hComp d i hdeg]
  ring


/-- The scalar overlap coefficient in the degree-one physical objective. -/
def bValue (c z : ℝ) : ℝ :=
  (1-c^2)/(1-c^2+c^2*z)

theorem actual_plane_objective_scalar {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hpq1 : p + q = 1) (c alpha beta lambda : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    planeObjective (repeatedHelper N p q) (planeProjection d i)
      c alpha beta lambda F W =
      (alpha*(bValue c (zAngle p q (d.h i))-lambda)*
        zAngle p q (d.h i) +
       (beta-alpha)*(1-c^2-lambda)*
        (p*q/hZero p q (d.h i)))/(N:ℝ) := by
  let t := d.h i
  let z := zAngle p q t
  let k := p*q/hZero p q t
  let l := p*q/hOne p q t
  let a := 1-c^2
  have ht0 := (d.high_mem i).1
  have ht1 := (d.high_mem i).2
  have hh0 : 0<hZero p q t :=
    C149.DRE43LocalPhysicalProjector.local_hZero_pos p q t hp hq hqp ht0
  have hh1 : 0<hOne p q t :=
    C149.DRE43LocalPhysicalProjector.local_hOne_pos p q t hp hq hqp ht1
  have hsum : hZero p q t+hOne p q t=1 := by
    dsimp [hZero,hOne]
    linarith
  have hzsum : z=k+l := by
    dsimp [z,k,l,zAngle]
    field_simp
    nlinarith [hsum]
  have hzBounds := C149.OnePlaneScalar.zAngle_bounds p q t
    hp hq hqp.le hpq1 ht0 ht1
  have hzEq : z=C149.OnePlaneScalar.zAngle p q t := by
    rw [C149.OnePlaneScalar.zAngle_formula p q t
      hp hq hqp.le hpq1 ht0 ht1]
    dsimp [z,zAngle,hZero,hOne,C149.OnePlaneScalar.hZero,
      C149.OnePlaneScalar.hOne]
    congr 1
    ring
  rw [← hzEq] at hzBounds
  have hz0 : 0≤z := by
    have hpos : 0<p*q := mul_pos hp hq
    nlinarith [hzBounds.1]
  have hc2 : c^2<1 := by nlinarith
  have hden : 0<1-c^2*(1-z) := by
    have hcz : 0≤c^2*z := mul_nonneg (sq_nonneg c) hz0
    nlinarith
  have hB : a + a*(c^2*(1-z)/(1-c^2*(1-z))) = bValue c z := by
    dsimp [a,bValue]
    have hden' : 1-c^2+c^2*z=1-c^2*(1-z) := by ring
    rw [hden']
    field_simp
    ring
  rw [actual_plane_objective_raw hN p q hp hq hqp hpq1
    c alpha beta lambda hc hc1 F W hF hW hComp d i hdeg]
  change (beta*(a-lambda)*k+alpha*(a-lambda)*l+
    alpha*(a*(c^2*(1-z)/(1-c^2*(1-z))))*(k+l))/(N:ℝ) =
    (alpha*(bValue c z-lambda)*z+
      (beta-alpha)*(a-lambda)*k)/(N:ℝ)
  rw [← hzsum, ← hB]
  rw [hzsum]
  ring


/-- The source DRE43 equation (43.2) objective evaluated at a feasible z;
`S_lambda` is its maximum over the closed interval `[4*p*q,1]`. -/
def scalarSupport (p q c alpha beta lambda z : ℝ) : ℝ :=
  alpha*(bValue c z-lambda)*z+
    (beta-alpha)*(1-c^2-lambda)*C149.OnePlaneScalar.mPlus p q z

theorem actual_plane_objective_le_scalar_support {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hpq1 : p + q = 1) (c alpha beta lambda : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (hba : alpha ≤ beta) (hla : lambda ≤ 1 - c ^ 2)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    planeObjective (repeatedHelper N p q) (planeProjection d i)
      c alpha beta lambda F W ≤
      scalarSupport p q c alpha beta lambda (zAngle p q (d.h i))/(N:ℝ) := by
  have ht0 := (d.high_mem i).1
  have ht1 := (d.high_mem i).2
  have hmax := C149.OnePlaneScalar.mPlus_eq_max_masses
    p q (d.h i) hp hq hqp.le hpq1 ht0 ht1
  have hk : p*q/hZero p q (d.h i) ≤
      C149.OnePlaneScalar.mPlus p q (zAngle p q (d.h i)) := by
    have hzEq : zAngle p q (d.h i) =
        C149.OnePlaneScalar.zAngle p q (d.h i) := by
      rw [C149.OnePlaneScalar.zAngle_formula p q (d.h i)
        hp hq hqp.le hpq1 ht0 ht1]
      dsimp [zAngle,hZero,hOne,C149.OnePlaneScalar.hZero,
        C149.OnePlaneScalar.hOne]
      congr 1
      ring
    rw [hzEq]
    calc
      p*q/hZero p q (d.h i) =
          C149.OnePlaneScalar.kMass p q (d.h i) := rfl
      _ ≤ max (C149.OnePlaneScalar.kMass p q (d.h i))
          (C149.OnePlaneScalar.lMass p q (d.h i)) := le_max_left _ _
      _ = C149.OnePlaneScalar.mPlus p q
          (C149.OnePlaneScalar.zAngle p q (d.h i)) := hmax.symm
  have hcoef : 0≤(beta-alpha)*(1-c^2-lambda) :=
    mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hla)
  have hnum :
      alpha*(bValue c (zAngle p q (d.h i))-lambda)*
          zAngle p q (d.h i) +
        (beta-alpha)*(1-c^2-lambda)*(p*q/hZero p q (d.h i)) ≤
      scalarSupport p q c alpha beta lambda
          (zAngle p q (d.h i)) := by
    dsimp [scalarSupport]
    nlinarith [mul_le_mul_of_nonneg_left hk hcoef]
  rw [actual_plane_objective_scalar hN p q hp hq hqp hpq1
    c alpha beta lambda hc hc1 F W hF hW hComp d i hdeg]
  exact div_le_div_of_nonneg_right hnum (by positivity)

theorem actual_plane_objective_le_support_bound {N : ℕ} {L J : Type*}
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hpq1 : p + q = 1) (c alpha beta lambda S : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (hba : alpha ≤ beta) (hla : lambda ≤ 1 - c ^ 2)
    (hS : ∀ z, 4 * p * q ≤ z → z ≤ 1 →
      scalarSupport p q c alpha beta lambda z ≤ S)
    (F : Matrix (Fin N ⊕ Fin N) L ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (d : PairedNormalForm (whitenedProjection (repeatedHelper N p q) W))
    (i : Fin N) (hdeg : degree d i = 1) :
    planeObjective (repeatedHelper N p q) (planeProjection d i)
      c alpha beta lambda F W ≤ S/(N:ℝ) := by
  have hloc := actual_plane_objective_le_scalar_support hN p q hp hq
    hqp hpq1 c alpha beta lambda hc hc1 hba hla
    F W hF hW hComp d i hdeg
  have ht0 := (d.high_mem i).1
  have ht1 := (d.high_mem i).2
  have hb := C149.OnePlaneScalar.zAngle_bounds p q (d.h i)
    hp hq hqp.le hpq1 ht0 ht1
  have hzEq : zAngle p q (d.h i) =
      C149.OnePlaneScalar.zAngle p q (d.h i) := by
    rw [C149.OnePlaneScalar.zAngle_formula p q (d.h i)
      hp hq hqp.le hpq1 ht0 ht1]
    dsimp [zAngle,hZero,hOne,C149.OnePlaneScalar.hZero,
      C149.OnePlaneScalar.hOne]
    congr 1
    ring
  rw [← hzEq] at hb
  exact hloc.trans (div_le_div_of_nonneg_right
    (hS _ hb.1 hb.2) (by positivity))

end C149.DRE43LocalPhysicalObjective
