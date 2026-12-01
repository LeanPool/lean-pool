/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitPaperScalar
public import LeanPool.C149.C149QubitLateScalar
public import LeanPool.C149.C149QubitRankUpper
public import LeanPool.C149.C149DRE46ParametricPhysicalCurve

/-! The fixed-control later qubit curve uses one actual extracted rank.
Rank zero is bounded by the product line; positive ranks use the scalar angle
support. The latter is not replaced by global Phi. All internal scalar upper
premises are discharged here before the physical conclusion. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.QubitLatePhysical
open C149.DRE46Scalar
open C149.QubitLateScalar
open C149.DRE44.QubitPhysicalProfileLower
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.AnchorPhysicalLimit
open C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper

/-- The literal compact qubit H equals the angle output on every capacity
parameter d<v<=1, without a global-product support equality. -/
theorem H_at_capacity (v : ℝ) (hv : d < v) (hv1 : v ≤ 1) :
    C149.DRE44.FixedAnchorSupport.H (C v)=Y v := by
  have hs := interior_slope_signs v hv
  have hc0 := (C149.DRE46SameWitness.ParametricPhysicalCurve.C_pos v hv).le
  have hvI : v∈Set.Icc d 1 := ⟨hv.le,hv1⟩
  apply le_antisymm
  · unfold C149.DRE44.FixedAnchorSupport.H
    apply max_le
    · have hmin := mul_le_mul_of_nonneg_left (min_le_left (C v) (2:ℝ))
        (show (0:ℝ)≤3/4 by norm_num)
      have hp := product_at_capacity_le_Y v hvI
      dsimp [a] at hp
      exact hmin.trans hp
    · obtain ⟨z,hz,he⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 (C v)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at hz
      have hzI : z∈Set.Icc d 1 := by simpa only [d, Set.mem_Icc] using hz
      rw [←he]
      have hfix := C149.QubitPaperScalar.fixedZ_angle_support
        (slope v) z (C v) hs.1.le hs.2.2.le hzI hc0
      have hS := le_angleMax (slope v) z hzI
      rw [angleMax_slope_value v hv hv1] at hS
      have hval : slope v*C v+S (slope v) v=Y v := by unfold S C Y; ring
      linarith
  · have hlow := C149.QubitPaperScalar.fixedZ_le_H v (C v) hvI hc0
    rw [C149.QubitPaperScalar.fixedZ_at_capacity v hvI] at hlow
    exact hlow

/-- Exact support evaluation with the same scalar S used by the rank upper. -/
theorem later_rank_support (v : ℝ) (hv : d < v) (hv1 : v ≤ 1) :
    slope v*C v+C149.QubitRankUpper.S (slope v)=Y v := by
  exact support_at_capacity v hv hv1

/-- The lower family already covers every physical angle up to one; its
parameter restriction here is the true physical interval, not z1. -/
theorem physical_profile_curve_liminf
    (v : ℝ) (hv : d < v) (hv1 : v ≤ 1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    (Y v:EReal)≤Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop := by
  have hzlo : 4*(4/5:ℝ)*(1/5)≤v := by dsimp [d] at hv; linarith
  have h := fixedZ_physical_profile_liminf (4/5) (1/5) (1/2) 1 2 v (C v)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hzlo hv1
    (C149.DRE46SameWitness.ParametricPhysicalCurve.C_pos v hv)
    sigma0 sigma1 hkappa hK hnoise x hx mode
  rw [C149.QubitPaperScalar.fixedZ_at_capacity v ⟨hv.le,hv1⟩] at h
  exact h

/-- The later physical upper keeps rank zero separate, then applies the angle
support to the actual positive rank, before any physical supremum. -/
theorem physical_profile_curve_limsup
    (v : ℝ) (hv : z1 ≤ v) (hv1 : v ≤ 1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤ (Y v:EReal) := by
  have hzd : d<z1 := by have := z1_bounds.1; dsimp [d]; linarith
  have hvd : d<v := lt_of_lt_of_le hzd hv
  have hs := late_slope_signs v hv hv1
  have hmargin : slope v≤C149.QubitRankUpper.sourceMargin := by
    rw [C149.QubitRankUpper.sourceMargin_eq]
    exact hs.2.2.1.le
  have hp : (3/4:ℝ)*min (C v) 2≤Y v := by
    have hm := mul_le_mul_of_nonneg_left (min_le_left (C v) (2:ℝ))
      (show (0:ℝ)≤3/4 by norm_num)
    exact hm.trans (product_at_capacity_le_Y v ⟨hvd.le,hv1⟩)
  have hu := C149.QubitRankUpper.physical_profile_limsup
    (C v) (Y v) (slope v)
    (C149.DRE46SameWitness.ParametricPhysicalCurve.C_pos v hvd) hs.1.le hmargin
    (later_rank_support v hvd hv1).le hp mode sigma0 sigma1 hkappa hK hnoise x hx
  have he : (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T:EReal)) =ᶠ[atTop]
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) := by
    filter_upwards [sourceNoise_qubit_profile_eventually_eq
      (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
    rw [hT]
  rw [←limsup_congr he]
  exact hu

/-- Matched lower and rank-retaining upper for the complete later curve. -/
theorem physical_profile_curve_tendsto_ereal
    (v : ℝ) (hv : z1 ≤ v) (hv1 : v ≤ 1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    Tendsto
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop (𝓝 (Y v:EReal)) := by
  have hzd : d<z1 := by have := z1_bounds.1; dsimp [d]; linarith
  exact tendsto_of_le_liminf_of_limsup_le
    (physical_profile_curve_liminf v (lt_of_lt_of_le hzd hv) hv1 mode sigma0 sigma1
      hkappa hK hnoise x hx)
    (physical_profile_curve_limsup v hv hv1 mode sigma0 sigma1 hkappa hK hnoise x hx)

theorem physical_profile_curve_tendsto
    (v : ℝ) (hv : z1 ≤ v) (hv1 : v ≤ 1)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v))) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (Y v)) :=
  EReal.tendsto_coe.mp
    (physical_profile_curve_tendsto_ereal v hv hv1 mode sigma0 sigma1 hkappa hK hnoise x hx)

/-- Every input from one through9/5 has the actual physical literal-H limit.
No angle, rank, optimizer or desired limit is supplied by the caller. -/
theorem physical_profile_late_literalH_tendsto
    (xi : ℝ) (hxi : xi ∈ Set.Icc (1 : ℝ) (9 / 5))
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop
      (𝓝 (C149.DRE44.FixedAnchorSupport.H xi)) := by
  obtain ⟨v,hv,hCv⟩ := exists_late_angle xi hxi
  have hzd : d<z1 := by have := z1_bounds.1; dsimp [d]; linarith
  have hvd := lt_of_lt_of_le hzd hv.1
  have hxv : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 (C v)) := by
    simpa only [hCv] using hx
  have h := physical_profile_curve_tendsto v hv.1 hv.2 mode sigma0 sigma1
    hkappa hK hnoise x hxv
  have he : C149.DRE44.FixedAnchorSupport.H xi=Y v := by
    rw [←hCv]
    exact H_at_capacity v hvd hv.2
  rwa [←he] at h

end C149.QubitLatePhysical
