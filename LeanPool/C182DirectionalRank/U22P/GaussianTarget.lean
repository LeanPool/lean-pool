/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.LaguerreWindow

/-! The common normal target has a rigorously positive lower L2 norm on
a full interval lying above the support plane. Its lower factor is relative
to the actual coefficient Hilbert norm; no lower bound on T is assumed. -/

@[expose] public section
noncomputable section
namespace U22P
open U22V.Laguerre MeasureTheory Set
/-- The squared packet amplitude weighted by the shifted Gaussian at `z`. -/
def targetMass {n : ℕ} (c : Fin (n + 1) → ℂ) (R b η z : ℝ) :=
  Real.exp (-R*(η + z/(2*b*R) + b)^2)*‖packet c z‖^2

theorem targetMass_factor {n : ℕ} (c : Fin (n + 1) → ℂ) {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (η z :
    ℝ) :
    targetMass c R b η z =
    Real.exp (-R*b^2-2*R*b*η-R*(η+z/(2*b*R))^2)*packetMass c z := by
  unfold targetMass packetMass
  rw [←mul_assoc,←Real.exp_add]
  congr 2
  field_simp; ring

theorem gaussianTarget_window {n : ℕ} (c : Fin (n + 1) → ℂ) {R b η : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hη : 0 ≤ η) :
    let k := 2*b*R
    let L := window n
    k⁻¹*(Real.exp (-R*b^2-2*R*b*η-R*(η+L/k)^2)*(3/4*(∑ i, ‖c i‖^2))) ≤
      ∫ x in Ioc η (η+L/k), Real.exp (-R*(x+b)^2)*‖packet c (k*(x-η))‖^2 := by
  dsimp only
  let k := 2*b*R
  let L := window n
  have hk : 0<k := by dsimp [k]; positivity
  have hL : 0≤L := by dsimp [L,window]; positivity
  let a := Real.exp (-R*b^2-2*R*b*η-R*(η+L/k)^2)
  have ha : 0≤a := (Real.exp_pos _).le
  have tm_pos (z) : 0 ≤ targetMass c R b η z := by unfold targetMass; positivity
  have pm_pos (z) : 0 ≤ packetMass c z := by unfold packetMass; positivity
  have mass_meas : Measurable (targetMass c R b η) := by
    unfold targetMass
    exact (by fun_prop : Measurable (fun z : ℝ => Real.exp (-R*(η+z/(2*b*R)+b)^2))).mul
      ((packet_measurable c).norm.pow_const 2)
  have hi : IntegrableOn (packetMass c) (Ioc 0 L) :=
    (packetMass_integrable c).mono_set Ioc_subset_Ioi_self
  have hj : IntegrableOn (targetMass c R b η) (Ioc 0 L) := by
    apply hi.mono' mass_meas.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (tm_pos z),targetMass_factor c hR hb]
    apply mul_le_of_le_one_left (pm_pos z)
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hR.le (sq_nonneg b), mul_nonneg (mul_nonneg hR.le hb.le) hη,
      mul_nonneg hR.le (sq_nonneg (η+z/(2*b*R)))]
  have comp := setIntegral_mono_on (hi.const_mul a) hj measurableSet_Ioc (fun z hz => by
    rw [targetMass_factor c hR hb]
    apply mul_le_mul_of_nonneg_right _ (pm_pos z)
    apply Real.exp_le_exp.mpr
    have u : η+z/k ≤ η+L/k := add_le_add_right (div_le_div_of_nonneg_right hz.2 hk.le) _
    have v : 0 ≤ η+z/k := add_nonneg hη (div_nonneg hz.1.le hk.le)
    have sq := (sq_le_sq₀ v (v.trans u)).mpr u
    change -R*b^2-2*R*b*η-R*(η+L/k)^2 ≤ -R*b^2-2*R*b*η-R*(η+z/k)^2
    linarith [mul_le_mul_of_nonneg_left sq hR.le])
  rw [integral_const_mul] at comp
  have low := (mul_le_mul_of_nonneg_left (packetMass_window c) ha).trans comp
  have sub := intervalIntegral.integral_comp_mul_sub (f := targetMass c R b η)
    (a := η) (b := η+L/k) hk.ne' (k*η)
  have end1 : k*η-k*η=0 := sub_self _
  have end2 : k*(η+L/k)-k*η=L := by field_simp; ring
  rw [end1,end2,intervalIntegral.integral_of_le (by linarith [div_nonneg hL hk.le]),
      intervalIntegral.integral_of_le hL,smul_eq_mul] at sub
  change k⁻¹*(a*(3/4*(∑ i, ‖c i‖^2))) ≤ _
  refine (mul_le_mul_of_nonneg_left low (inv_nonneg.mpr hk.le)).trans_eq ?_
  rw [←sub]
  apply integral_congr_ae
  filter_upwards with x
  unfold targetMass
  have e₁ : η + (k*x-k*η)/k + b = x+b := by field_simp; ring
  have e₂ : k*x-k*η = k*(x-η) := by ring
  change Real.exp (-R*(η+(k*x-k*η)/k+b)^2)*‖packet c (k*x-k*η)‖^2 = _
  rw [e₁,e₂]

end U22P
