/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralRawPadding
public import LeanPool.C149.C149GeneralQubitSingletonUpper
public import LeanPool.C149.C149GeneralQubitProfileUpper

/-!
Physical lower witnesses for the fixed-overlap and scalar qubit rate profiles.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C149.GeneralQubitProfileLower
open C003B.BlockGap C149.GeneralRateProfile C149.GeneralActiveRates
open C149.DRE41.InputLog C149.DRE41.FixedOutputUmegaki
open C149.DRE41.ExactInputCalibration C149.DRE43ThresholdSupport
open C149.DRE41.CappedSpectrum C149.DRE41.SortedOutputLog
open C149.DRE44.OnePlaneNativeY C149.DRE44.QubitFaithfulExactLower
open C149.DRE44.QubitPhysicalProfileLower C149.DRE44OnePlane
open C149.OnePlaneScalar C149.DRE43Completion
open C149.GeneralQubitSingletonUpper

/-- Any genuine partial-frame tuple with its raw budget gives a literal
source-rate lower value after recapping; raw rates may exceed both caps. -/
theorem nativeY_le_profile
    {H I J : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (tau C0 : Matrix H H ℂ) (c alpha beta xi : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta)
    (hC0 : C0.PosSemidef) (hC1 : (tau - C0).PosSemidef)
    (U : Matrix H I ℂ) (V : Matrix H J ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (g0 : I → ℝ) (g1 : J → ℝ) (hg0 : ∀ i, 0 ≤ g0 i) (hg1 : ∀ i, 0 ≤ g1 i)
    (hcross : Uᴴ * tau * V = 0) (hbudget : rawInputCoefficient tau C0 U V g0 g1 ≤ xi) :
    nativeY tau C0 c U V g0 g1 alpha beta≤ profile tau c alpha beta xi := by
  let G0 := rawExponent U (fun i => min (g0 i) beta)
  let G1 := rawExponent V (fun i => min (g1 i) alpha)
  have hb : 0≤ beta := ha.trans hab
  have hG0 := capped_generator_posSemidef U g0 hg0 beta hb
  have hG1 := capped_generator_posSemidef V g1 hg1 alpha ha
  have hcap0 : G0≤ beta • (1 : Matrix H H ℂ) :=
    Matrix.le_iff.mpr (capped_generator_upper_residual U hU g0 beta hb)
  have hcap1 : G1≤ alpha • (1 : Matrix H H ℂ) :=
    Matrix.le_iff.mpr (capped_generator_upper_residual V hV g1 alpha ha)
  have hcomp : G0*tau*G1=0 := rawExponent_compatible tau U V _ _ hcross
  have hcost : rTr (C0*G0)+rTr ((tau-C0)*G1)≤ xi := by
    change inputCoefficient C0 U (fun i => min (g0 i) beta)+
      inputCoefficient (tau-C0) V (fun i => min (g1 i) alpha)≤ xi
    exact (add_le_add (inputCoefficient_mono C0 hC0 U _ _ (fun i => min_le_left _ _))
      (inputCoefficient_mono _ hC1 V _ _ (fun i => min_le_left _ _))).trans hbudget
  obtain ⟨F0,F1,rho0,rho1,heq0,heq1,hF⟩ := exists_feasible_of_generators
    tau C0 G0 G1 alpha beta xi hC0 hC1 hG0 hG1 hcap0 hcap1 hcomp hcost
  have he : nativeY tau C0 c U V g0 g1 alpha beta=
      physicalRateOutput C0 (tau-C0) c beta F0 F1 rho0 rho1 := by
    unfold nativeY
    apply physicalRateOutput_eq_of_generators C0 (tau-C0) c beta hc hc1
    · exact (rateMatrix_eigenframe _ _).trans heq0.symm
    · exact (rateMatrix_eigenframe _ _).trans heq1.symm
  rw [he]
  exact output_le_profile tau C0 c alpha beta xi hc hc1 hb F0 F1 rho0 rho1 hF

/-- The source opposite split attains literal G_z in the compact rate
optimization, including equal preparation exponents. -/
theorem fixedZValue_le_profile_strict_spectrum
    (p q c alpha beta z xi : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (hzlo : 4 * p * q ≤ z) (hzhi : z ≤ 1) (hxi : 0 < xi) :
    fixedZValue p q c alpha beta z xi≤ profile (tau p q) c alpha beta xi := by
  have hz : 0< z := lt_of_lt_of_le (by positivity : 0<4*p*q) hzlo
  obtain ⟨t,ht0,htHalf,htz,htm,hy⟩ := exists_oriented_nativeY p q c alpha beta z
    hp hq hqp hpq hc hc1 ha hab hzlo hzhi
  have ht1 : t≤1 := by linarith
  obtain ⟨hg0,hg1,horder,hrate⟩ := raw_rates p q alpha z xi hz ha hxi
  have hin : rawInputCoefficient (tau p q) (C0 p q t) (F p q t) (W p q t)
      (fun _ => rawRate0 p q alpha z xi) (fun _ => rawRate1 alpha z xi)=xi := by
    rw [one_plane_rawInputCoefficient p q t _ _ hp hq hqp ht0 ht1,htm]
    have hl : lMass p q t=z-mPlus p q z := by
      change kMass p q t+lMass p q t=z at htz
      linarith
    rw [hl]
    nlinarith [hrate]
  obtain ⟨hU,hV⟩ := frames_isometry p q t hp hq hqp ht0 ht1
  obtain ⟨hC0,hC1,hsplit⟩ := comparison_split p q t hp hq ht0 ht1
  have hC1' : (tau p q-C0 p q t).PosSemidef := by
    rw [←hsplit]
    simpa using hC1
  have hlower := nativeY_le_profile (tau p q) (C0 p q t) c alpha beta xi
    hc hc1 ha.le hab hC0 hC1' (F p q t) (W p q t) hU hV
    (fun _ => rawRate0 p q alpha z xi) (fun _ => rawRate1 alpha z xi)
    (fun _ => hg0.le) (fun _ => hg1.le)
    (opposite_annihilation p q t hp hq).2.2 hin.le
  rw [hy _ _ hg0 hg1,raw_rates_twoCutScalar p q c alpha beta z xi hz ha hab] at hlower
  exact hlower

theorem fixedZValue_zero (p q c alpha beta z : ℝ)
    (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hz : 0 ≤ z) :
    fixedZValue p q c alpha beta z 0=0 := by
  have hαz : 0≤ alpha*z := mul_nonneg ha hz
  have hm : 0≤ mPlus p q z := by unfold mPlus; positivity
  have hcap : 0≤(beta-alpha)*mPlus p q z := mul_nonneg (sub_nonneg.mpr hab) hm
  unfold fixedZValue
  rw [min_eq_left hαz,max_eq_right (by linarith : 0-alpha*z≤0),min_eq_left hcap]
  ring

/-- At the equal helper spectrum the angle domain collapses to z=1; its
entire capped branch is dominated by the actual product source tuple. -/
theorem fixedZValue_le_product_equal_spectrum
    (p q c alpha beta z xi : ℝ) (hpq : p + q = 1) (heq : p = q)
    (hc : 0 ≤ c) (hc1 : c < 1) (hab : alpha ≤ beta)
    (hzlo : 4 * p * q ≤ z) (hzhi : z ≤ 1) :
    fixedZValue p q c alpha beta z xi≤(1-c^2)*min xi beta := by
  have hp : p=1/2 := by linarith
  have hq : q=1/2 := by linarith
  have hz : z=1 := by nlinarith
  subst p; subst q; subst z
  have ha' : 0≤1-c^2 := by nlinarith
  have hb : C149.DRE43LocalPhysicalObjective.bValue c 1=1-c^2 := by
    unfold C149.DRE43LocalPhysicalObjective.bValue
    rw [show 1-c^2+c^2*1=1 by ring,div_one]
  have hm : mPlus (1/2) (1/2) 1=1/2 := by norm_num [mPlus]
  unfold fixedZValue
  rw [hb,hm,mul_one]
  have hcap : 0≤(beta-alpha)*(1/2:ℝ) := by nlinarith
  have hbracket : min xi alpha+min (max (xi-alpha) 0) ((beta-alpha)*(1/2))≤ min xi beta := by
    apply le_min
    · by_cases hx : xi≤ alpha
      · rw [min_eq_left hx,max_eq_right (sub_nonpos.mpr hx),min_eq_left hcap]
        simp
      · have hx' : alpha≤ xi := le_of_not_ge hx
        rw [min_eq_right hx',max_eq_left (sub_nonneg.mpr hx')]
        linarith [min_le_left (xi-alpha) ((beta-alpha)*(1/2:ℝ))]
    · have h0 := min_le_right xi alpha
      have h1 := min_le_right (max (xi-alpha) 0) ((beta-alpha)*(1/2:ℝ))
      linarith
  nlinarith [mul_le_mul_of_nonneg_left hbracket ha']

/-- The complete literal qubit curve is a source-rate lower value for all
the source's weak spectrum and exponent orders, including zero input. -/
theorem literalH_le_profile
    (p q c alpha beta xi : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    max ((1-c^2)*min xi beta) (angleMaximum p q c alpha beta xi)≤
      profile (tau p q) c alpha beta xi := by
  have hproduct := C149.GeneralRawPadding.product_output_le_profile (tau p q)
    (tau_faithful p q hp hq hpq).1.posSemidef (tau_faithful p q hp hq hpq).2
    c alpha beta xi hc hc1 ha.le (ha.le.trans hab) hxi
  apply max_le hproduct
  obtain ⟨z,hz,he⟩ := exists_angleMaximum p q c alpha beta xi hp hq hpq hc hc1
  rw [←he]
  by_cases hzero : xi=0
  · subst xi
    rw [fixedZValue_zero p q c alpha beta z ha.le hab
      (le_trans (by positivity : 0≤4*p*q) hz.1)]
    exact profile_nonneg (tau p q) c alpha beta 0
      (tau_faithful p q hp hq hpq).1.posSemidef hc hc1 ha.le (ha.le.trans hab) le_rfl
  · by_cases heq : p=q
    · exact (fixedZValue_le_product_equal_spectrum p q c alpha beta z xi
        hpq heq hc hc1 hab hz.1 hz.2).trans hproduct
    · exact fixedZValue_le_profile_strict_spectrum p q c alpha beta z xi hp hq
        (lt_of_le_of_ne hqp (Ne.symm heq)) hpq hc hc1 ha hab hz.1 hz.2
        (lt_of_le_of_ne hxi (Ne.symm hzero))

/-- Exact literal source matrix-to-scalar qubit optimizer reduction. This
retains arbitrary complex generators/comparisons, weak spectrum and exponent
orders, and the zero-input endpoint. The scalar angle maximum is inside H. -/
theorem profile_eq_literalH
    (p q c alpha beta xi : ℝ) (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    profile (tau p q) c alpha beta xi=
      max ((1-c^2)*min xi beta) (angleMaximum p q c alpha beta xi) :=
  le_antisymm
    (C149.GeneralQubitProfileUpper.profile_le_literalH p q c alpha beta xi
      hp hq hpq hc hc1 ha hab hxi)
    (literalH_le_profile p q c alpha beta xi hp hq hqp hpq hc hc1 ha hab hxi)

end C149.GeneralQubitProfileLower
