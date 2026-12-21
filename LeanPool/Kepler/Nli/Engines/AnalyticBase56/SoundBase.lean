/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.SoundOperations

/-! # Arctangent identities and analytic enclosure soundness -/

@[expose] public section

namespace Kepler.Nli.Engines.AnalyticBase56

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Filter
open scoped Topology BigOperators

/-! ## 4. Shared `arctan` Möbius Identities & Generic `evalDihMobiusFromDen` Soundness -/

theorem arctan_eq_pi4_sub {t : ℝ} (ht : -1 < t) :
    Real.arctan t = Real.pi / 4 - Real.arctan ((1 - t) / (1 + t)) := by
  have h1 : 0 < 1 + t := by linarith
  set u : ℝ := (1 - t) / (1 + t)
  have hu_gt_neg1 : -1 < u := by
    have : u + 1 = 2 / (1 + t) := by dsimp [u]; field_simp [h1.ne']; ring
    linarith [show 0 < u + 1 by rw [this]; positivity]
  have hu_lt : Real.arctan u < Real.pi / 2 := Real.arctan_lt_pi_div_two u
  have hu_gt : -(Real.pi / 4) < Real.arctan u := by
    have := Real.arctan_strictMono hu_gt_neg1
    rwa [Real.arctan_neg, Real.arctan_one] at this
  have h2 : -(Real.pi / 2) < Real.pi / 4 - Real.arctan u := by linarith
  have h3 : Real.pi / 4 - Real.arctan u < Real.pi / 2 := by linarith
  rw [← Real.arctan_tan h2 h3]; congr 1
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four,
    Real.cos_pi_div_four,
      Real.sin_arctan, Real.cos_arctan]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
  field_simp [hs2, hsq, h1.ne']; dsimp [u]; field_simp [h1.ne']; ring

theorem arctan_eq_pi4_add {t : ℝ} (ht : -1 < t) :
    Real.arctan t = Real.pi / 4 + Real.arctan ((t - 1) / (t + 1)) := by
  have h := arctan_eq_pi4_sub ht
  have heq : (t - 1) / (t + 1) = -((1 - t) / (1 + t)) := by ring
  rw [heq, Real.arctan_neg]; linarith

theorem arctan_shift_lo {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by linarith)
  rw [Real.arctan_one] at h
  have hdiv : (t + 1) / (1 - t * 1) = (t + 1) * (1 - t)⁻¹ := by rw [mul_one, div_eq_mul_inv]
  rw [hdiv] at h; linarith

theorem arctan_shift_hi {t : ℝ} (ht : -1 < t) :
    3 * (Real.pi / 4) + Real.arctan ((t - 1) * (t + 1)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := -1) (by linarith)
  rw [Real.arctan_neg, Real.arctan_one] at h
  have hdiv : (t + -1) / (1 - t * -1) = (t - 1) * (t + 1)⁻¹ := by
    rw [show t + -1 = t - 1 by ring, show 1 - t * -1 = t + 1 by ring, div_eq_mul_inv]
  rw [hdiv] at h; linarith

theorem evalDihMobiusFromDen_encl {b : CBox6}
    (hpi2 : siMem siPi2 (Real.pi / 2)) (hpi4 : siMem siPi4 (Real.pi / 4))
    {fDih den0F d4F : (Fin 6 → ℝ) → ℝ} {den0 dxOpp : AJ} {sm : Nat} {R : AJ}
    (hden0 : AEncl b den0F den0) (hdx : AEncl b d4F dxOpp)
    (_hden0_pos : ∀ x, boxMemV2 b x → 0 < den0F x)
    (_hden0_cont : Continuous den0F)
    (hopen_eq : ∀ x, boxMemV2 b x → ∀ᶠ y in 𝓝 x, 0 < den0F y ∧ fDih y = Real.pi / 2 + Real.arctan
      (-(d4F y) * (den0F y)⁻¹))
    (hres : evalDihMobiusFromDen (mkSBox56 b) den0 dxOpp sm = some R) :
    AEncl b fDih R := by
  set box := mkSBox56 b
  unfold evalDihMobiusFromDen at hres; dsimp only at hres
  match hm : sm % 4 with
  | 0 =>
    simp only [hm] at hres
    obtain ⟨iD, hiD, hres⟩ := opt_some hres
    injection hres with hR; subst hR
    obtain ⟨_, hiDA⟩ := aInvPos_encl hden0 hiD
    have hmul := aMulWith_encl (aNeg_encl hdx) hiDA
      (VA := siNegK (aCalcVBPB box dxOpp).1) (PA := fgNeg (aCalcVBPB box dxOpp).2)
      (VB := (aCalcVBPB box iD).1) (PB := (aCalcVBPB box iD).2)
      (fun x hx => siMem_negK (aCalcVBPB_mem hdx hx).1)
      (fun i x hx => by
        have hp : partial1 i (fun y => -d4F y) x = -partial1 i d4F x := by
          unfold partial1; change (fderiv ℝ (-d4F) x) _ = _; rw [fderiv_neg]; rfl
        have hfg : fgGet (fgNeg (aCalcVBPB box dxOpp).2) i = siNegK (fgGet (aCalcVBPB box dxOpp).2
          i) := by
          fin_cases i <;> rfl
        rw [hfg, hp]; exact siMem_negK ((aCalcVBPB_mem hdx hx).2 i))
      (fun x hx => (aCalcVBPB_mem hiDA hx).1)
      (fun i x hx => (aCalcVBPB_mem hiDA hx).2 i)
    refine aEncl_of_ev (aEncl_const_add (aAtan_encl hmul) hpi2) fun x hx => ?_
    filter_upwards [hopen_eq x hx] with y ⟨_, heq⟩
    exact heq.symm
  | 1 =>
    simp only [hm] at hres
    obtain ⟨iD, hiD, hres⟩ := opt_some hres
    injection hres with hR; subst hR
    have hnum := aSub_encl hden0 hdx
    have hden := aAdd_encl hden0 hdx
    obtain ⟨hden_pos, hiDA⟩ := aInvPos_encl hden hiD
    have hmul := aMulWith_encl hnum hiDA
      (fun x hx => (aCalcVBPB_mem hnum hx).1) (fun i x hx => (aCalcVBPB_mem hnum hx).2 i)
      (fun x hx => (aCalcVBPB_mem hiDA hx).1) (fun i x hx => (aCalcVBPB_mem hiDA hx).2 i)
    refine aEncl_of_ev (aEncl_const_add (aAtan_encl hmul) hpi4) fun x hx => ?_
    have ho := (hopen_eq x hx).and ((hden.diff2 x hx).continuousAt.eventually (isOpen_Ioi.mem_nhds
      (hden_pos x hx)))
    filter_upwards [ho] with y ⟨⟨hd0, heq⟩, hyden⟩
    set t : ℝ := -d4F y * (den0F y)⁻¹
    have hnt : -1 < -t := by
      have : 1 - t = (den0F y + d4F y) / den0F y := by dsimp [t]; field_simp [hd0.ne']; ring
      linarith [show 0 < 1 - t by rw [this]; exact div_pos hyden hd0]
    have hid := arctan_eq_pi4_sub hnt; rw [Real.arctan_neg] at hid
    have hfrac : (1 - -t) / (1 + -t) = (den0F y - d4F y) * (den0F y + d4F y)⁻¹ := by
      dsimp [t]; field_simp [hd0.ne', hyden.ne']
    rw [hfrac] at hid; rw [heq]; dsimp [t] at hid; linarith
  | _ + 2 =>
    simp only [hm] at hres
    obtain ⟨iD, hiD, hres⟩ := opt_some hres
    injection hres with hR; subst hR
    have hnum := aSub_encl (aNeg_encl hdx) hden0
    have hden := aSub_encl hden0 hdx
    obtain ⟨hden_pos, hiDA⟩ := aInvPos_encl hden hiD
    have hmul := aMulWith_encl hnum hiDA
      (fun x hx => (aCalcVBPB_mem hnum hx).1) (fun i x hx => (aCalcVBPB_mem hnum hx).2 i)
      (fun x hx => (aCalcVBPB_mem hiDA hx).1) (fun i x hx => (aCalcVBPB_mem hiDA hx).2 i)
    refine aEncl_of_ev (aEncl_const_add (aAtan_encl hmul) (siMem_addK hpi2 hpi4)) fun x hx => ?_
    have ho := (hopen_eq x hx).and ((hden.diff2 x hx).continuousAt.eventually (isOpen_Ioi.mem_nhds
      (hden_pos x hx)))
    filter_upwards [ho] with y ⟨⟨hd0, heq⟩, hyden⟩
    set t : ℝ := -d4F y * (den0F y)⁻¹
    have ht : -1 < t := by
      have : t + 1 = (den0F y - d4F y) / den0F y := by dsimp [t]; field_simp [hd0.ne']; ring
      linarith [show 0 < t + 1 by rw [this]; exact div_pos hyden hd0]
    have hid := arctan_eq_pi4_add ht
    have hfrac : (t - 1) / (t + 1) = (-d4F y - den0F y) * (den0F y - d4F y)⁻¹ := by
      have hne2 : -d4F y + den0F y ≠ 0 := by linarith
      dsimp [t]; field_simp [hd0.ne', hyden.ne', hne2]; ring
    rw [hfrac] at hid; rw [heq]; dsimp [t] at hid; linarith

end Kepler.Nli.Engines.AnalyticBase56
