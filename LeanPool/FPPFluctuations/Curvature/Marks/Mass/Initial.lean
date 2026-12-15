/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Values
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.WalkComparison
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.NearMinimum
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Cut
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionPricing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import Mathlib.Tactic.Linarith

/-! Initial-cut separation for the telescoping sum (pl:4271–4272, 4297). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Rounding the midpoint can lose at most one unit of the half-gap. -/
theorem mass_initial_spacing (pr : LayerProblem) (R S : ℝ)
    (hgrp : ∀ J, (pr.grp J).Nonempty)
    (hgap : ∀ y ∈ pr.grp .A, ∀ w ∈ pr.grp .B, S ≤ (w : ℝ) - y)
    (hS : 2 * R + 1 < S / 2 - 1) :
    (∀ y ∈ pr.grp .A, (y : ℝ) + (2 * R + 1) < initCutoff pr) ∧
    (∀ w ∈ pr.grp .B, (initCutoff pr : ℝ) + (2 * R + 1) < w) := by
  let a := (pr.grp .A).max' (hgrp .A)
  let b := (pr.grp .B).min' (hgrp .B)
  have hab := hgap a (Finset.max'_mem _ _) b (Finset.min'_mem _ _)
  have hc : initCutoff pr = (a + b) / 2 := by
    unfold initCutoff
    rw [← Finset.coe_max' (hgrp .A), ← Finset.coe_min' (hgrp .B)]
    rfl
  have hlo : a + b - 1 ≤ 2 * initCutoff pr := by rw [hc]; omega
  have hhi : 2 * initCutoff pr ≤ a + b := by rw [hc]; omega
  have hl : (a : ℝ) + b - 1 ≤ 2 * (initCutoff pr : ℝ) := by exact_mod_cast hlo
  have hu : 2 * (initCutoff pr : ℝ) ≤ (a : ℝ) + b := by exact_mod_cast hhi
  constructor
  · intro y hy
    have hy' : (y : ℝ) ≤ a := by exact_mod_cast Finset.le_max' _ y hy
    linarith only [hy', hl, hab, hS]
  · intro w hw
    have hw' : (b : ℝ) ≤ w := by exact_mod_cast Finset.min'_le _ w hw
    linarith only [hw', hu, hab, hS]

private theorem mass_initial_label {μ : PtNorm 1} {t b : ℝ} {L : ℕ}
    {pr : LayerProblem} {ω : Config 1} {y : ℤ} :
    LabelOne μ t L pr ω 0 b y ↔ y ≤ initCutoff pr := by
  simp only [LabelOne, true_and, ne_eq, not_true_eq_false, false_and, or_false]

private theorem mass_initial_classMin {μ : PtNorm 1} {t b : ℝ} {L : ℕ}
    {pr : LayerProblem} {ω : Config 1} {y : ℤ}
    (hA : ∀ a ∈ pr.grp .A, a ≤ initCutoff pr)
    (hB : ∀ c ∈ pr.grp .B, initCutoff pr < c) :
    let J := strictLabelClass (LabelOne μ t L pr ω 0 b y)
    classMin μ t L pr ω 0 b y = arrival μ t L pr J ω 0 y + (strictCharge b J : EReal) := by
  classical
  by_cases hy : y ≤ initCutoff pr
  · have hnot : y ∉ pr.grp .B := fun hm => (hB _ hm).not_ge hy
    simp [mass_initial_label, hy, strictLabelClass, classMin, strictCharge, arrival, hnot]
  · have hnot : y ∉ pr.grp .A := fun hm => hy (hA _ hm)
    simp [mass_initial_label, hy, strictLabelClass, classMin, strictCharge, arrival, hnot]

private theorem mass_initial_option_start {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {J : Cls} {ω aux : Config 1} {κ : OptionKind} {W : OptionWalk L d pr.m 0 κ}
    {v : ℝ} (hv : optionValue μ t L d pr J ω aux W = (v : EReal)) :
    W.y₁ ∈ pr.grp J := by
  have h := repair_option_start_mem hv
  have hy : W.y₀ = W.y₁ := by
    have he : cutSite L 0 W.y₀ = cutSite L 0 W.y₁ := by
      apply Walk.eq_of_length_eq_zero (p := W.pre)
      by_contra hn
      have hnil : ¬W.pre.Nil := fun hp => hn (Walk.length_eq_zero_iff.mpr hp)
      have hd := W.pre_layered.1 _ (Walk.firstDart_mem_darts hnil)
      omega
    exact congrArg (fun z : Vertex 1 => z.2 0) he
  rwa [← hy]

private theorem mass_initial_selected_option {μ : PtNorm 1} {t b r : ℝ} {L d : ℕ}
    {pr : LayerProblem} {ω : RSample} {w : ℤ} {e : Bool} (hm : 0 < pr.m)
    (hA : ∀ a ∈ pr.grp .A, a ≤ initCutoff pr)
    (hB : ∀ c ∈ pr.grp .B, initCutoff pr < c)
    (hH : continuation μ t L pr (primaryField ω) 1 (w - boolShift d e) ≠ ⊥)
    (hHt : continuation μ t L pr (primaryField ω) 1 (w - boolShift d e) ≠ ⊤)
    (h : classMin μ t L pr (primaryField ω) 1 b w +
      continuation μ t L pr (primaryField ω) 1 (w - boolShift d e) < (r : EReal)) :
    let J := strictLabelClass (LabelOne μ t L pr (primaryField ω) 1 b w)
    ∃ (W : OptionWalk L d pr.m 0 ⟨none, false, e⟩) (v : ℝ),
      W.y₂ = w ∧
      (LabelOne μ t L pr (primaryField ω) 0 b W.y₁ ↔ LabelOne μ t L pr (primaryField ω) 1 b w) ∧
      optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (v : EReal) ∧
      v + strictCharge b J < r := by
  classical
  dsimp only
  let J := strictLabelClass (LabelOne μ t L pr (primaryField ω) 1 b w)
  let H := continuation μ t L pr (primaryField ω) 1 (w - boolShift d e)
  rw [strict_classMin_eq_charge (by decide : 1 ≤ 1)] at h
  change arrival μ t L pr J (primaryField ω) 1 w + (strictCharge b J : EReal) + H <
    (r : EReal) at h
  have hlt : arrival μ t L pr J (primaryField ω) 1 w < (r : EReal) - H -
      (strictCharge b J : EReal) :=
    (EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2
      ((EReal.lt_sub_iff_add_lt (.inl hH) (.inl hHt)).2 h)
  rw [arrival] at hlt
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp hlt
  have hval : optionMin μ t L d pr J (primaryField ω) (auxField ω) 0
        ⟨none, false, e⟩ y w + (strictCharge b J : EReal) < (r : EReal) := by
    simp only [optionMin, OptionKind.field, boolShift, Bool.false_eq_true, ite_false, sub_zero]
    change arrival μ t L pr J (primaryField ω) 0 y + layerKernel μ t L 0 (primaryField ω) y w +
      H + (strictCharge b J : EReal) < (r : EReal)
    rw [add_right_comm]
    exact (EReal.lt_sub_iff_add_lt (.inl hH) (.inl hHt)).1
      ((EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hy)
  obtain ⟨W, _, hw, v, hv, hvr⟩ := strict_exists_charged_optionWalk_of_lt hm hH hval
  have hstart := mass_initial_option_start hv
  refine ⟨W, v, hw, ?_, hv, hvr⟩
  rw [mass_initial_label]
  by_cases he : LabelOne μ t L pr (primaryField ω) 1 b w
  · exact iff_of_true (hA _ (by simpa only [J, strictLabelClass, he, ite_true] using hstart)) he
  · exact iff_of_false (fun hy => (hB _ (by simpa only [J, strictLabelClass, he, ite_false] using
    hstart)).not_ge hy) he

/-- Initial option walks on opposite sides cannot have short crossings with a common exit.
Together with the transfer comparisons this rules out a difference of the displaced values. -/
theorem mass_dStar_initial_eq_zero {μ : PtNorm 1} {t R E u vp vm : ℝ} {L d n : ℕ}
    {pr : LayerProblem} {ω : RSample} {b : ℝ} (hm : 0 < pr.m) (hn : 1 ≤ n)
    (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hA : ∀ a ∈ pr.grp .A, (a : ℝ) + (2 * R + 1) < initCutoff pr)
    (hB : ∀ c ∈ pr.grp .B, (initCutoff pr : ℝ) + (2 * R + 1) < c)
    (hpv : vPlus μ t L d pr ω 0 b = (vp : EReal))
    (hmv : vMinus μ t L d n pr ω 0 b = (vm : EReal))
    (hpu : vp < u) (hmu : vm < u)
    (hH : ∀ w : ℤ, continuation μ t L pr (primaryField ω) 1 w ≠ ⊥ ∧
      continuation μ t L pr (primaryField ω) 1 w ≠ ⊤)
    (hshift : ∀ w : ℤ, |(w : ℝ)| ≤ (n : ℝ) ^ 2 →
      continuation μ t L pr (primaryField ω) 1 (w + d) ≤
        continuation μ t L pr (primaryField ω) 1 w + (E : EReal))
    (hshort : ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible n → ∀ W : OptionWalk L d pr.m 0 κ,
      ∀ v : ℝ, optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (v : EReal) →
      v + strictCharge b J < u + E →
      |(W.y₁ : ℝ)| ≤ (n : ℝ) ^ 2 ∧ |(W.y₂ : ℝ)| ≤ (n : ℝ) ^ 2 ∧
      ∀ x ∈ W.mid.support, |lineOffset t 0 (x - cutSite L 0 (W.y₁ - boolShift d κ.dispCut))| ≤ R) :
    dStar μ t L d n pr ω 0 b = 0 := by
  let Ω := primaryField ω
  let z := cutoff μ t L pr Ω 0 b
  have hz : z = ((initCutoff pr : ℝ) : EReal) := by simp only [z, cutoff, ite_true]
  have hzc : z = ⊤ ∨ z = ⊥ ∨ ∃ j : ℤ, z = ((j : ℝ) : EReal) := Or.inr (Or.inr ⟨_, hz⟩)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hnR (by decide)
  have hAl (y : ℤ) (hy : y ∈ pr.grp .A) : y ≤ initCutoff pr := by
    exact_mod_cast (show (y : ℝ) ≤ initCutoff pr by linarith only [hA y hy, hR])
  have hBl (y : ℤ) (hy : y ∈ pr.grp .B) : initCutoff pr < y := by
    exact_mod_cast (show (initCutoff pr : ℝ) < y by linarith only [hB y hy, hR])
  have hlabel (y : ℤ) : LabelOne μ t L pr Ω 0 b y ↔ ((y : ℝ) : EReal) ≤ z := by
    rw [mass_initial_label, hz, EReal.coe_le_coe_iff, Int.cast_le]
  have hfar {J κ} {W : OptionWalk L d pr.m 0 κ} {v : ℝ}
      (hv : optionValue μ t L d pr J Ω (auxField ω) W = (v : EReal))
      (hj : ∃ j : ℤ, z = ((j : ℝ) : EReal) ∧ |(W.y₁ : ℝ) - j| ≤ R + 1 / 2) : False := by
    obtain ⟨j, hj, hd⟩ := hj
    have he : j = initCutoff pr := by
      exact_mod_cast (EReal.coe_eq_coe_iff.mp (hj.symm.trans hz))
    subst j
    have hs := mass_initial_option_start hv
    cases J with
    | A => linarith only [hA _ hs, (abs_le.mp hd).1, hR]
    | B => linarith only [hB _ hs, (abs_le.mp hd).2, hR]
  suffices he : vp = vm by rw [dStar, hpv, hmv, he, sub_self]
  by_contra hne
  rcases (Ne.lt_or_gt (show vp ≠ vm from hne)) with hp | hm'
  · let r := min vm u
    have hr : vPlus μ t L d pr ω 0 b < (r : EReal) := by
      rw [hpv, EReal.coe_lt_coe_iff]
      exact lt_min hp hpu
    rw [vPlus, dispMin] at hr
    obtain ⟨w, hw⟩ := iInf_lt_iff.mp hr
    let e := strictLabelBit (LabelOne μ t L pr Ω 1 b w)
    rw [strict_labelShift_eq_boolShift] at hw
    obtain ⟨W, v, _, hbits, hv, hvr⟩ :=
      mass_initial_selected_option (e := e) hm hAl hBl (hH _).1 (hH _).2 hw
    obtain ⟨hWy, _, hmotion⟩ := hshort _ _ (Or.inl ⟨rfl, rfl⟩) W v hv
      ((hvr.trans_le (min_le_right vm u)).trans_le (le_add_of_nonneg_right hE))
    simp only [boolShift, Bool.false_eq_true, ite_false, sub_zero] at hmotion
    have he : strictLabelBit (LabelOne μ t L pr Ω 0 b W.y₁) = e := congrArg strictLabelBit (propext
    hbits)
    have hv' :
        optionValue μ t L d pr (strictLabelClass (LabelOne μ t L pr Ω 1 b w)) Ω (auxField ω) W +
        (strictCharge b (strictLabelClass (LabelOne μ t L pr Ω 1 b w)) : EReal) <
        vMinus μ t L d n pr ω 0 b := by
      rw [hv, hmv, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact hvr.trans_le (min_le_left vm u)
    exact hfar hv (strict_cutoff_near_plus _ hm W hR (hWy.trans hn23)
      (hlabel _) he hzc hmotion hv')
  · let r := min vp u
    have hr : vMinus μ t L d n pr ω 0 b < (r : EReal) := by
      rw [hmv, EReal.coe_lt_coe_iff]
      exact lt_min hm' hmu
    rw [vMinus] at hr
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp hr
    obtain ⟨w, hw⟩ := iInf_lt_iff.mp hy
    let J := strictLabelClass (LabelOne μ t L pr Ω 0 b y)
    let e := strictLabelBit (LabelOne μ t L pr Ω 0 b y)
    let κ : OptionKind := ⟨some (truncCut n z), e, false⟩
    rw [mass_initial_classMin hAl hBl, strict_labelShift_eq_boolShift] at hw
    have hw' : optionMin μ t L d pr J Ω (auxField ω) 0 κ y w +
        (strictCharge b J : EReal) < (r : EReal) := by
      let A := arrival μ t L pr J Ω 0 y
      let K := layerKernel μ t L 0 (lagModField μ t L d n pr ω 0 b) (y - boolShift d e) w
      let H := continuation μ t L pr Ω 1 w
      let C := (strictCharge b J : EReal)
      change A + C + K + H < (r : EReal) at hw
      simp only [optionMin, OptionKind.field, κ, boolShift, Bool.false_eq_true, ite_false, sub_zero]
      change A + K + H + C < (r : EReal)
      rwa [show A + K + H + C = A + C + K + H by ac_rfl]
    obtain ⟨W, hWy, _, v, hv, hvr⟩ := strict_exists_charged_optionWalk_of_lt hm (hH _).1 hw'
    have hvu := hvr.trans_le (min_le_right vp u)
    obtain ⟨hWy', hWw, hmotion⟩ := hshort J κ (strict_truncCut_admissible e hzc) W v hv
      (hvu.trans_le (le_add_of_nonneg_right hE))
    have he : strictLabelBit (LabelOne μ t L pr Ω 0 b W.y₁) = e := by rw [hWy]
    have hv' : optionValue μ t L d pr J Ω (auxField ω) W + (strictCharge b J : EReal) <
        vPlus μ t L d pr ω 0 b := by
      rw [hv, hpv, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact hvr.trans_le (min_le_left vp u)
    have hcont : continuation μ t L pr Ω 1 (W.y₂ + boolShift d e) ≤
        continuation μ t L pr Ω 1 W.y₂ + (E : EReal) := by
      cases heq : e with
      | false =>
        simp only [boolShift, Bool.false_eq_true, ite_false, add_zero]
        exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr hE)
      | true => exact hshift W.y₂ hWw
    rcases strict_cutoff_near_minus_or_opposite J hm W hR (hWy'.trans hn23)
        (hlabel _) he hzc hmotion hcont hv' with hnear | ⟨hopp, hmove, hcost⟩
    · exact hfar hv hnear
    · let w' := W.y₂ + boolShift d e
      have hcheap : classMin μ t L pr Ω 1 b w' + continuation μ t L pr Ω 1 w' <
          ((u + E : ℝ) : EReal) := by
        refine hcost.trans_lt ?_
        rw [hv, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        exact add_lt_add_left hvu E
      have hcheap' : classMin μ t L pr Ω 1 b w' + continuation μ t L pr Ω 1
          (w' - boolShift d false) < ((u + E : ℝ) : EReal) := by
        simpa only [boolShift, Bool.false_eq_true, ite_false, sub_zero] using hcheap
      obtain ⟨U, v', hU, hbits, hUv, hUvr⟩ := mass_initial_selected_option hm hAl hBl
        (hH _).1 (hH _).2 hcheap'
      obtain ⟨_, _, hUmove⟩ := hshort _ _ (Or.inl ⟨rfl, rfl⟩) U v' hUv hUvr
      have hoff := hUmove _ U.mid.end_mem_support
      simp only [boolShift, Bool.false_eq_true, ite_false, sub_zero] at hoff
      rw [Nat.cast_zero, repair_lineOffset_crossing t L 0 U.y₁ U.y₂, hU] at hoff
      have hdist : |(W.y₁ : ℝ) - U.y₁| ≤ 2 * R := by
        have h₁ := abs_le.mp (show |(w' : ℝ) - W.y₁ - t * L| ≤ R from hmove)
        have h₂ := abs_le.mp hoff
        exact abs_le.mpr ⟨by linarith only [h₁.2, h₂.1], by linarith only [h₁.1, h₂.2]⟩
      have hW := mass_initial_option_start hv
      have hUs := mass_initial_option_start hUv
      rw [← hbits] at hopp
      rw [mass_initial_label, mass_initial_label] at hopp
      by_cases hy₁ : W.y₁ ≤ initCutoff pr
      · have hy₂ : ¬U.y₁ ≤ initCutoff pr := fun hh => hopp (iff_of_true hy₁ hh)
        have hmA : W.y₁ ∈ pr.grp .A := by simpa only [J, ← hWy, mass_initial_label,
        strictLabelClass, hy₁, ite_true] using hW
        have hmB : U.y₁ ∈ pr.grp .B := by simpa only [← hbits, mass_initial_label, strictLabelClass,
        hy₂, ite_false] using hUs
        linarith only [hA _ hmA, hB _ hmB, (abs_le.mp hdist).1, hR]
      · have hy₂ : U.y₁ ≤ initCutoff pr := by by_contra hh; exact hopp (iff_of_false hy₁ hh)
        have hmB : W.y₁ ∈ pr.grp .B := by simpa only [J, ← hWy, mass_initial_label,
        strictLabelClass, hy₁, ite_false] using hW
        have hmA : U.y₁ ∈ pr.grp .A := by simpa only [← hbits, mass_initial_label, strictLabelClass,
        hy₂, ite_true] using hUs
        linarith only [hB _ hmB, hA _ hmA, (abs_le.mp hdist).2, hR]

end FPPCurvature
