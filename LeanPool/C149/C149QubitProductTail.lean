/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitLatePhysical

/-! Fixed-control product and saturation tail. The zero multiplier is applied
to the same actual extracted rank; its angle support is27/20, while rank zero
uses the actual product bound. This is a physical exact/budget statement,
not a conclusion inferred from a concavified envelope equality. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.QubitProductTail
open C149.DRE46Scalar C149.QubitLateScalar
open C149.DRE44.QubitPhysicalProfileLower
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.AnchorPhysicalLimit
open C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper

private theorem terminal_angle_le_product (xi : ℝ) (hxi : (9 / 5 : ℝ) ≤ xi) :
    (27/20:ℝ)≤(3/4:ℝ)*min xi 2 := by
  have hm : (9/5:ℝ)≤ min xi 2 := le_min hxi (by norm_num)
  nlinarith

/-- The literal H is the product line followed by its saturation plateau. -/
theorem H_product_tail (xi : ℝ) (hxi : (9 / 5 : ℝ) ≤ xi) :
    C149.DRE44.FixedAnchorSupport.H xi=(3/4:ℝ)*min xi 2 := by
  have hx0 : 0≤xi := by linarith
  have hang : angleMaximum (4/5) (1/5) (1/2) 1 2 xi≤(3/4:ℝ)*min xi 2 := by
    obtain ⟨z,hz,he⟩ := exists_angleMaximum (4/5:ℝ) (1/5) (1/2) 1 2 xi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hz
    have hzI : z∈Set.Icc d 1 := by simpa only [d,Set.mem_Icc] using hz
    have hf := C149.QubitPaperScalar.fixedZ_angle_support 0 z xi
      (by norm_num) (by norm_num [a]) hzI hx0
    have hs := le_angleMax 0 z hzI
    rw [angleMax_zero] at hs
    have hp := terminal_angle_le_product xi hxi
    rw [←he]
    linarith
  exact max_eq_left hang

/-- No extra scientific premise is needed to use multiplier zero. -/
theorem zero_le_sourceMargin : 0≤C149.QubitRankUpper.sourceMargin := by
  exact C149DRE43AnchorScalar.anchorSlope_pos.le.trans
    C149.DRE44.AnchorPhysicalUpper.anchor_source_margin

/-- The all-pairs physical tail upper, still split on the actual rank. -/
theorem physical_profile_product_limsup
    (xi : ℝ) (hxi : (9 / 5 : ℝ) ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤
      ((3/4:ℝ)*min xi 2:EReal) := by
  have hs : C149.QubitRankUpper.S 0=(27/20:ℝ) := supportMax_zero
  have hbound : (0:ℝ)*xi+C149.QubitRankUpper.S 0≤(3/4:ℝ)*min xi 2 := by
    rw [zero_mul,zero_add,hs]
    exact terminal_angle_le_product xi hxi
  have hu := C149.QubitRankUpper.physical_profile_limsup
    xi ((3/4:ℝ)*min xi 2) 0 (by linarith) (by norm_num) zero_le_sourceMargin
    hbound le_rfl mode sigma0 sigma1 hkappa hK hnoise x hx
  have he : (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T:EReal)) =ᶠ[atTop]
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) := by
    filter_upwards [sourceNoise_qubit_profile_eventually_eq
      (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
    rw [hT]
  rw [←limsup_congr he]
  exact hu

/-- The same actual faithful exact product family attains the physical tail. -/
theorem physical_profile_product_tendsto
    (xi : ℝ) (hxi : (9 / 5 : ℝ) ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop
      (𝓝 ((3/4:ℝ)*min xi 2)) := by
  obtain ⟨htau,ht⟩ := C149.DRE44.QubitFaithfulExactLower.tau_faithful
    (4/5:ℝ) (1/5) (by norm_num) (by norm_num) (by norm_num)
  have hlo' : (((3/4:ℝ)*min xi 2:ℝ):EReal)≤Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop := by
    apply ereal_le_liminf_of_eventual_eps_lower
    intro eps heps
    have hlo := C149.DRE44.ProductPhysicalLower.product_physical_profile_lower
      (C149.DRE44OnePlane.tau (4/5) (1/5)) htau ht (1/2) 1 2 xi
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
      sigma0 sigma1 hkappa hK hnoise x hx mode eps heps
    filter_upwards [hlo] with T hT
    norm_num at hT
    change (3/4:ℝ)*min xi 2-eps ≤
      noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T
    linarith only [hT.2.2]
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hlo'
    (physical_profile_product_limsup xi hxi mode sigma0 sigma1 hkappa hK hnoise x hx))

end C149.QubitProductTail
