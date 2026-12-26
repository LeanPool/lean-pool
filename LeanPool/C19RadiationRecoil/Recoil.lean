/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Balance

/-! # Signed first recoil and matched controls -/

@[expose] public section
namespace RadiationPressure

open LeanDirac C19Core.CoarseGraining LeanGauge.Matter Complex
open scoped BigOperators
noncomputable section

private def sample (on : Bool) (dir : ℝ) (z : Plane) : SiteVector :=
  let p := atSite (launch on dir true) z
  let s i := atSite (launch on dir false) i
  let w i := channels (s i)
  2 • s z - p + tau • (localForce (s z) + transportResponse (s z)
    ((12 : ℝ) • (w (z + 1) - w z) + (12 : ℝ) • (w (z - 1) - w z)))

private theorem second_sample (on : Bool) (dir : ℝ) (z : Plane) :
    atSite (second on dir) z = sample on dir z := by
  have h := congrFun (native_vector_step geometry dt (launch on dir true) (launch on dir false)) z
  change atSite (second on dir) z = _ at h
  rw [h]
  simp [sample, vectorForce, vectorLayer, planarStencil, dt_sq]

private abbrev load : ℝ := 3 * amplitude ^ 10 / 19 ^ 8
private abbrev spread : ℝ := 12 * tau * radius / 361
private abbrev midAxial : ℝ := radius * (1 + tau * (load - 1 - 24 / 361))
private abbrev farAxial : ℝ := radius * (1 + tau * load)
private abbrev midMatter : ℝ := 1 - tau * (radius ^ 2 + 1 + 24 * radius ^ 2 / 361)

private def psiMid : C3 := vec ((midMatter : ℂ) + I) 0 0
private def psiRight : C3 := vec (spread * radius : ℝ) 0 0
private def psiLeft : C3 := vec (spread * radius : ℝ) 0 (-spread * u : ℝ)
private def chiMid : C3 := vec (12 * tau * u : ℝ) (12 * tau * v : ℝ) midAxial
private def chiRight : C3 := vec 0 0 farAxial
private def chiLeft (dir : ℝ) : C3 := vec (clockCos * u + (12 * tau + dir * clockSin) * v : ℝ)
  (clockCos * v - (12 * tau + dir * clockSin) * u : ℝ) radius

private lemma plane_arithmetic :
    ((0 : Plane) - 1 = -1) ∧ ((-1 : Plane) + 1 = 0) ∧ ((-1 : Plane) - 1 = -2) ∧
      ((-2 : Plane) - 1 = 3) ∧ ((-2 : Plane) + 1 = -1) ∧ ((1 : Plane) - 1 = 0) ∧
      ((3 : Plane) + 1 = -2) ∧ ((3 : Plane) - 1 = 2) ∧ ((2 : Plane) - 1 = 1) := by decide

private lemma separate_planes :
    (1 : Plane) ≠ 0 ∧ (2 : Plane) ≠ 0 ∧ (-1 : Plane) ≠ 0 ∧ (-2 : Plane) ≠ 0 ∧
      (0 : Plane) ≠ -1 ∧ (0 : Plane) ≠ -2 ∧ (1 : Plane) ≠ -1 ∧ (1 : Plane) ≠ -2 ∧
      (2 : Plane) ≠ -1 ∧ (2 : Plane) ≠ -2 ∧ (-1 : Plane) ≠ -2 ∧ (-2 : Plane) ≠ -1 ∧
      (2 : Plane) ≠ 1 := by decide

attribute [local simp] plane_arithmetic separate_planes

private theorem mid_sample (dir : ℝ) :
    sample true dir 0 = (psiMid, chiMid) := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    norm_num [sample, atSite, launch, matter, chiSample, maskSample, vec,
      channels, wedge, wedgeAdjoint, localForce, onsiteGradient, stateOfLayer, transportResponse,
      c3ScaleReal, density, Fin.sum_univ_three, Complex.normSq_apply, psiMid, chiMid,
      Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul, c3Zero]
  ring

private theorem right_sample (dir : ℝ) :
    sample true dir 1 = (psiRight, chiRight) := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    norm_num [sample, atSite, launch, matter, chiSample, maskSample, vec,
      channels, wedge, wedgeAdjoint, localForce, onsiteGradient, stateOfLayer, transportResponse,
      c3ScaleReal, density, Fin.sum_univ_three, Complex.normSq_apply, psiRight, chiRight,
      Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul, c3Zero]

private theorem left_sample (dir : ℝ) :
    sample true dir (-1) = (psiLeft, chiLeft dir) := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    norm_num [sample, atSite, launch, matter, chiSample, maskSample, vec,
      channels, wedge, wedgeAdjoint, localForce, onsiteGradient, stateOfLayer, transportResponse,
      c3ScaleReal, density, Fin.sum_univ_three, Complex.normSq_apply, psiLeft, chiLeft,
      Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul,
      c3Zero] <;> ring

private theorem far_psi_zero (on : Bool) (dir : ℝ) (z : Plane)
    (h₀ : z ≠ 0) (h₁ : z ≠ 1) (hm : z ≠ -1) : (second on dir).psi z = 0 := by
  have hplus : z + 1 ≠ 0 := by intro h; apply hm; linear_combination h
  have hminus : z - 1 ≠ 0 := by intro h; apply h₁; linear_combination h
  change (atSite (second on dir) z).1 = 0
  rw [second_sample]
  funext j
  fin_cases j <;>
    simp [sample, atSite, launch, matter, h₀, hplus, hminus, channels, wedge, wedgeAdjoint,
      localForce, onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal, Pi.smul_apply]

private def linkOverlap (c p d q : C3) : ℝ :=
  ∑ j, cross (wedge c p j) (wedge d q j)

private theorem overlap_samples (on : Bool) (dir : ℝ) (z w : Plane) :
    overlap (second on dir) z w = linkOverlap (sample on dir z).2 (sample on dir z).1
      (sample on dir w).2 (sample on dir w).1 := by
  rw [← second_sample, ← second_sample]
  rfl

private theorem outside_overlap (on : Bool) (dir : ℝ) (z w : Plane)
    (h₀ : w ≠ 0) (h₁ : w ≠ 1) (hm : w ≠ -1) : overlap (second on dir) z w = 0 := by
  simp [overlap, LeanGauge.area, far_psi_zero on dir w h₀ h₁ hm, wedge, cross, Fin.sum_univ_three]

private abbrev fluxScale : ℝ := 12 * tau / 361
private def signedRight : ℝ := -fluxScale * linkOverlap chiMid psiMid chiRight psiRight
private def signedLeft (dir : ℝ) : ℝ := -fluxScale * linkOverlap chiMid psiMid (chiLeft dir) psiLeft

private theorem third_right_charge (dir : ℝ) :
    linkCharge (second true dir) (third true dir) 1 = signedRight := by
  have h := linkCharge_step (launch true dir false) (second true dir) 1
  have hz : linkCharge (launch true dir false) (second true dir) 1 = 0 := by
    simp [linkCharge, launch, matter, cross]
  change linkCharge (second true dir) (third true dir) 1 - _ = _ at h
  rw [hz, sub_zero, outward_plane] at h
  rw [show (1 : Plane) + 1 = 2 by decide, show (1 : Plane) - 1 = 0 by decide,
    outside_overlap true dir 1 2 (by decide) (by decide) (by decide), zero_add,
    overlap_swap (second true dir) 1 0, overlap_samples, mid_sample, right_sample] at h
  rw [h, signedRight]
  ring

private theorem third_left_charge (dir : ℝ) :
    linkCharge (second true dir) (third true dir) (-1) = signedLeft dir := by
  have h := linkCharge_step (launch true dir false) (second true dir) (-1)
  have hz : linkCharge (launch true dir false) (second true dir) (-1) = 0 := by
    simp [linkCharge, launch, matter, cross]
  change linkCharge (second true dir) (third true dir) (-1) - _ = _ at h
  rw [hz, sub_zero, outward_plane] at h
  rw [show (-1 : Plane) + 1 = 0 by decide, show (-1 : Plane) - 1 = -2 by decide,
    outside_overlap true dir (-1) (-2) (by decide) (by decide) (by decide), add_zero,
    overlap_swap (second true dir) (-1) 0, overlap_samples, mid_sample, left_sample] at h
  rw [h, signedLeft]
  ring

private theorem sign_certificate :
    0 < signedRight - signedLeft 1 ∧ signedRight - signedLeft (-1) < 0 ∧
      0 < signedRight ∧ 0 < signedLeft 1 ∧ signedRight + signedLeft 1 < 1 / 100 := by
  norm_num [signedRight, signedLeft, linkOverlap, chiMid, psiMid, chiRight, psiRight,
    chiLeft, psiLeft,
    vec, cross, wedge, Fin.sum_univ_three, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

theorem forward_recoil : 0 < moment (second true 1) (third true 1) := by
  simpa [moment, third_right_charge, third_left_charge] using sign_certificate.1

/-- Flip just the incident phase history with the footprint and current layer held fixed. -/
theorem phase_direction_control : moment (second true (-1)) (third true (-1)) < 0 := by
  simpa [moment, third_right_charge, third_left_charge] using sign_certificate.2.1

theorem no_pulse_recoil : moment (second false 1) (third false 1) = 0 := by
  have even (old : Bool) : mirror (launch false 1 old) = launch false 1 old := by
    apply state_ext <;> funext z <;> simp [mirror, launch, matter, chiSample, neg_eq_zero]
  have s : mirror (second false 1) = second false 1 := by
    simp only [second, next, ← mirror_advance, even]
  have t : mirror (third false 1) = third false 1 := by
    simp only [third, next, ← mirror_advance, even, s]
  have hm := moment_mirror (second false 1) (third false 1)
  rw [s, t] at hm
  linarith

/-- Reversing the experiment keeps the target preparation and mirrors the
incident light. It gives the opposite first recoil under the same native step. -/
theorem mirrored_recoil :
    let p := mirror (launch true 1 true)
    let q := mirror (launch true 1 false)
    moment (next p q) (next q (next p q)) = -moment (second true 1) (third true 1) := by
  simpa only [second, third, next, mirror_advance] using
    moment_mirror (second true 1) (third true 1)

theorem recoil_charge_bounds :
    (∀ z, z ≠ 0 → z ≠ 1 → z ≠ -1 → linkCharge (second true 1) (third true 1) z = 0) ∧
      0 < linkCharge (second true 1) (third true 1) 1 ∧
      0 < linkCharge (second true 1) (third true 1) (-1) ∧
      linkCharge (second true 1) (third true 1) 1 +
        linkCharge (second true 1) (third true 1) (-1) < 1 / 100 := by
  refine ⟨fun z h₀ h₁ hm => ?_, ?_⟩
  · simp [linkCharge, far_psi_zero true 1 z h₀ h₁ hm, cross]
  · rw [third_right_charge, third_left_charge]
    exact sign_certificate.2.2

theorem central_charge_retained :
    99 / 100 < linkCharge (second true 1) (third true 1) 0 := by
  let q := linkCharge (second true 1) (third true 1)
  have hs : (∑ z, q z) = q 0 + q 1 + q (-1) := by
    calc
      (∑ z, q z) = ∑ z ∈ ({0, 1, -1} : Finset Plane), q z := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro z _ hz
        have hne : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
          simpa [not_or] using hz
        exact recoil_charge_bounds.1 z hne.1 hne.2.1 hne.2.2
      _ = _ := by
        simp [Finset.sum_insert, show (0 : Plane) ≠ 1 by decide,
          show (0 : Plane) ≠ -1 by decide, show (1 : Plane) ≠ -1 by decide, add_assoc]
  have ht : ∑ z, q z = 1 := third_total true 1
  have hside : q 1 + q (-1) < 1 / 100 := recoil_charge_bounds.2.2.2
  linarith

/-- The axial regulator acquires a transverse component in the very same
history used to read the recoil. -/
theorem regulator_responds : 0 < ((second true 1).chi 0 0).re := by
  have h := congrArg (fun x : SiteVector => (x.2 0).re) (second_sample true 1 0)
  change ((second true 1).chi 0 0).re = _ at h
  rw [h, mid_sample]
  norm_num [chiMid, vec]

/-- A charge-normalized forward kick on the selected freely evolving slab,
with the no-pulse, direction, and localization controls. -/
theorem recoil_experiment :
    let p := mirror (launch true 1 true)
    let q := mirror (launch true 1 false)
    0 < moment (second true 1) (third true 1) ∧
      moment (next p q) (next q (next p q)) = -moment (second true 1) (third true 1) ∧
      moment (second false 1) (third false 1) = 0 ∧
      moment (second true (-1)) (third true (-1)) < 0 ∧
      99 / 100 < linkCharge (second true 1) (third true 1) 0 := by
  exact ⟨forward_recoil, mirrored_recoil, no_pulse_recoil, phase_direction_control,
    central_charge_retained⟩

/-- On a plane where the material vector has only its first component, the
first regulator component has zero direct exterior-area force. The full
local well and the native spring remain in the update. -/
private theorem first_chi_component_step (p q : State Plane) (z : Plane)
    (hp : q.psi z 1 = 0) (hq : q.psi z 2 = 0) :
    (next p q).chi z 0 =
      2 * q.chi z 0 - p.chi z 0 +
      (tau : ℂ) * (-((density (q.psi z) + 3 * (density (q.chi z) - 19 ^ 2) ^ 5 /
        19 ^ 8 : ℝ) : ℂ) * q.chi z 0 +
        12 * (q.chi (z + 1) 0 - q.chi z 0) + 12 * (q.chi (z - 1) 0 - q.chi z 0)) := by
  have hh := congrFun (native_vector_step geometry dt p q) z
  change atSite (next p q) z = _ at hh
  have hc := congrArg (fun x : SiteVector => x.2 0) hh
  change (next p q).chi z 0 = _ at hc
  rw [hc]
  simp [vectorForce, vectorLayer, atSite, localForce, onsiteGradient, stateOfLayer, dt_sq,
    planarStencil, transportResponse, wedgeAdjoint, channels, c3ScaleReal, hp, hq,
    Complex.real_smul, Pi.smul_apply]
  ring

/-- The first regulator component strengthens at the slab on the same
measured interval in which the leading front has already reached plane one.
A front crossing is therefore insufficient as a clearance test. -/
theorem first_wake_and_front :
    ((second true 1).chi 0 0).re < ((third true 1).chi 0 0).re ∧
      0 < ((third true 1).chi 1 0).re := by
  have h0 : atSite (second true 1) 0 = (psiMid, chiMid) :=
    (second_sample true 1 0).trans (mid_sample 1)
  have hl : atSite (second true 1) (-1) = (psiLeft, chiLeft 1) :=
    (second_sample true 1 (-1)).trans (left_sample 1)
  have hr : atSite (second true 1) 1 = (psiRight, chiRight) :=
    (second_sample true 1 1).trans (right_sample 1)
  have far : ((second true 1).chi 2 0).re = 0 := by
    have e := congrArg (fun x : SiteVector => (x.2 0).re) (second_sample true 1 2)
    change ((second true 1).chi 2 0).re = _ at e
    rw [e]
    norm_num [sample, atSite, launch, matter, chiSample, maskSample, vec, channels, wedge,
      wedgeAdjoint, localForce, onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal,
      c3Zero, Prod.fst_smul, Prod.snd_smul, Pi.smul_apply,
      show (2 : Plane) + 1 = 3 by decide, show (3 : Plane) ≠ 0 by decide,
      show (3 : Plane) ≠ -1 by decide, show (3 : Plane) ≠ -2 by decide]
  have m0 : (second true 1).psi 0 = psiMid := congrArg Prod.fst h0
  have m1 : (second true 1).psi 1 = psiRight := congrArg Prod.fst hr
  have c0 : (second true 1).chi 0 = chiMid := congrArg Prod.snd h0
  have cl : (second true 1).chi (-1) = chiLeft 1 := congrArg Prod.snd hl
  have cr : (second true 1).chi 1 = chiRight := congrArg Prod.snd hr
  have ht (z : Plane) (a : (second true 1).psi z 1 = 0) (b : (second true 1).psi z 2 = 0) :=
    congrArg Complex.re (first_chi_component_step (launch true 1 false) (second true 1) z a b)
  have core := ht 0 (by simp [m0, psiMid, vec]) (by simp [m0, psiMid, vec])
  have tip := ht 1 (by simp [m1, psiRight, vec]) (by simp [m1, psiRight, vec])
  change ((third true 1).chi 0 0).re = _ at core
  change ((third true 1).chi 1 0).re = _ at tip
  constructor
  · rw [core, c0]
    norm_num [c0, cl, m0, cr, launch, chiSample, maskSample, chiMid, chiLeft, chiRight,
      psiMid, vec, density, Fin.sum_univ_three, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      show (0 : Plane) + 1 = 1 by decide]
  · rw [tip]
    norm_num [far, c0, cr, launch, chiSample, maskSample, chiMid, chiRight, vec,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      show (1 : Plane) + 1 = 2 by decide]

end
end RadiationPressure
