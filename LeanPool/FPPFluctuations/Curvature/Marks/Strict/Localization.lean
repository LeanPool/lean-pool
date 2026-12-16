/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Values
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Cut
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.NearMinimum
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Selection
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.WalkComparison
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import Mathlib.Tactic.Linarith

/-! A short competitor near the finite cutoff whenever the two displaced values differ. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem strict_exists_original_option_of_crossing {μ : PtNorm 1} {t : ℝ} {L d : ℕ}
    {pr : LayerProblem} {ω : RSample} {i : ℕ} (hi : i < pr.m) (hip : 1 ≤ i)
    {b r : ℝ} {y w : ℤ} {e : Bool}
    (hH : continuation μ t L pr (primaryField ω) (i + 1) (w - boolShift d e) ≠ ⊥)
    (h : classMin μ t L pr (primaryField ω) i b y + layerKernel μ t L i (primaryField ω) y w +
      continuation μ t L pr (primaryField ω) (i + 1) (w - boolShift d e) < (r : EReal)) :
    let J := strictLabelClass (LabelOne μ t L pr (primaryField ω) i b y)
    ∃ W : OptionWalk L d pr.m i ⟨none, false, e⟩, W.y₁ = y ∧ W.y₂ = w ∧
      ∃ v : ℝ, optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (v : EReal) ∧
        v + strictCharge b J < r := by
  dsimp only
  apply strict_exists_charged_optionWalk_of_lt hi hH
  rw [strict_classMin_eq_charge hip] at h
  simp only [optionMin, OptionKind.field, boolShift, Bool.false_eq_true, ite_false, sub_zero]
  have he (A B C D : EReal) : A + B + C + D = A + D + B + C := by ac_rfl
  rw [he]
  exact h

private theorem strict_cutoff_dist_of_opposite {z : EReal} {y y' : ℤ} {R : ℝ}
    (hy : |(y : ℝ) - y'| ≤ R)
    (hopp : ¬(((y : ℝ) : EReal) ≤ z ↔ ((y' : ℝ) : EReal) ≤ z))
    (hz : z = ⊤ ∨ z = ⊥ ∨ ∃ j : ℤ, z = ((j : ℝ) : EReal)) :
    ∃ j : ℤ, z = ((j : ℝ) : EReal) ∧ |(y : ℝ) - j| ≤ R := by
  by_cases h : ((y : ℝ) : EReal) ≤ z
  · have hn : z < ((y' : ℝ) : EReal) := lt_of_not_ge (fun h' => hopp (iff_of_true h h'))
    obtain ⟨j, hj, hjl, hjr⟩ := strict_cutoff_between h hn hz
    refine ⟨j, hj, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hJ : (j : ℝ) ≤ y' := by exact_mod_cast hjr.le
      linarith only [hJ, (abs_le.mp hy).1]
    · have hJ : (y : ℝ) ≤ j := by exact_mod_cast hjl
      linarith only [hJ, (abs_le.mp hy).2, (abs_le.mp hy).1]
  · have hy' : ((y' : ℝ) : EReal) ≤ z := by
      by_contra hn
      exact hopp (iff_of_false h hn)
    obtain ⟨j, hj, hjl, hjr⟩ := strict_cutoff_between hy' (lt_of_not_ge h) hz
    refine ⟨j, hj, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hJ : (j : ℝ) ≤ y := by exact_mod_cast hjr.le
      linarith only [hJ, (abs_le.mp hy).2, (abs_le.mp hy).1]
    · have hJ : (y' : ℝ) ≤ j := by exact_mod_cast hjl
      linarith only [hJ, (abs_le.mp hy).2]

/-- On the short-option and continuation-shift events the cheaper displaced value has a short
competitor at a bounded distance from the finite cutoff. The construction uses strict
subthreshold crossings and works even when an infimum over option walks has no known minimizer. -/
theorem strict_exists_localized_option {μ : PtNorm 1} {t R E u vp vm : ℝ} {L d n i : ℕ}
    {pr : LayerProblem} {ω : RSample} {b : ℝ} (hi : i < pr.m) (hip : 1 ≤ i)
    (hn : 1 ≤ n) (hR : 0 ≤ R) (hE : 0 ≤ E) (hscale : 2 * R + 1 ≤ (n : ℝ) ^ 2)
    (hlabel : ∀ y : ℤ, LabelOne μ t L pr (primaryField ω) i b y ↔
      ((y : ℝ) : EReal) ≤ cutoff μ t L pr (primaryField ω) i b)
    (hstrict : ∀ w : ℤ, arrival μ t L pr .A (primaryField ω) (i + 1) w ≠
      arrival μ t L pr .B (primaryField ω) (i + 1) w + (b : EReal))
    (hpv : vPlus μ t L d pr ω i b = (vp : EReal))
    (hmv : vMinus μ t L d n pr ω i b = (vm : EReal))
    (hdiff : vp ≠ vm) (hpu : vp < u) (hmu : vm < u)
    (hH : ∀ w : ℤ, continuation μ t L pr (primaryField ω) (i + 1) w ≠ ⊥ ∧
      continuation μ t L pr (primaryField ω) (i + 1) w ≠ ⊤)
    (hshift : ∀ w : ℤ, |(w : ℝ)| ≤ (n : ℝ) ^ 2 →
      continuation μ t L pr (primaryField ω) (i + 1) (w + d) ≤
        continuation μ t L pr (primaryField ω) (i + 1) w + (E : EReal))
    (hshort : ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible n → ∀ W : OptionWalk L d pr.m i κ,
      ∀ v : ℝ, optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (v : EReal) →
      v + strictCharge b J < u + E →
      |(W.y₁ : ℝ)| ≤ (n : ℝ) ^ 2 ∧ |(W.y₂ : ℝ)| ≤ (n : ℝ) ^ 2 ∧
      ∀ x ∈ W.mid.support, |lineOffset t 0 (x - cutSite L i (W.y₁ - boolShift d κ.dispCut))| ≤ R) :
    ∃ z : ℤ, cutoff μ t L pr (primaryField ω) i b = ((z : ℝ) : EReal) ∧
      |(z : ℝ)| ≤ 2 * (n : ℝ) ^ 2 ∧
      ∃ (J : Cls) (κ : OptionKind) (W : OptionWalk L d pr.m i κ) (v : ℝ),
        κ.IsExtAdmissible n ∧ optionValue μ t L d pr J (primaryField ω) (auxField ω) W = (v : EReal)
        ∧
        v + strictCharge b J < u ∧ |(W.y₁ : ℝ) - z| ≤ 2 * R + 1 := by
  have hz := strict_cutoff_cases hip hlabel
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hnR (by decide)
  have hzbound {z y : ℤ} (hy : |(y : ℝ)| ≤ (n : ℝ) ^ 2) (hzy : |(y : ℝ) - z| ≤ 2 * R + 1) :
      |(z : ℝ)| ≤ 2 * (n : ℝ) ^ 2 := by
    obtain ⟨hyl, hyr⟩ := abs_le.mp hy
    obtain ⟨hll, hlr⟩ := abs_le.mp hzy
    exact abs_le.mpr ⟨by linarith only [hyl, hlr, hscale], by linarith only [hyr, hll, hscale]⟩
  rcases hdiff.lt_or_gt with hp | hm
  · let r := min vm u
    have hr : vPlus μ t L d pr ω i b < (r : EReal) := by
      rw [hpv, EReal.coe_lt_coe_iff]
      exact lt_min hp hpu
    obtain ⟨y, w, heq, hcross⟩ := strict_exists_plus_optionMin_of_lt hip hstrict hH hr
    let e := strictLabelBit (LabelOne μ t L pr (primaryField ω) (i + 1) b w)
    have hs : labelShift μ t L d pr (primaryField ω) (i + 1) b w = boolShift d e :=
      strict_labelShift_eq_boolShift
    rw [hs] at hcross
    obtain ⟨W, hy, hw, v, hv, hvr⟩ :=
      strict_exists_original_option_of_crossing hi hip (hH _).1 hcross
    let J := strictLabelClass (LabelOne μ t L pr (primaryField ω) i b y)
    have hadm : (⟨none, false, e⟩ : OptionKind).IsExtAdmissible n := Or.inl ⟨rfl, rfl⟩
    have hvu := hvr.trans_le (min_le_right vm u)
    obtain ⟨hWy, _, hmotion⟩ := hshort J _ hadm W v hv (hvu.trans_le (le_add_of_nonneg_right hE))
    simp only [boolShift, Bool.false_eq_true, ite_false, sub_zero] at hmotion
    have he : strictLabelBit (LabelOne μ t L pr (primaryField ω) i b W.y₁) = e := by
      rw [hy, propext heq]
    have hv' : optionValue μ t L d pr J (primaryField ω) (auxField ω) W +
        (strictCharge b J : EReal) < vMinus μ t L d n pr ω i b := by
      rw [hv, hmv, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact hvr.trans_le (min_le_left vm u)
    obtain ⟨z, hcut, hd⟩ := strict_cutoff_near_plus J hi W hR (hWy.trans hn23)
      (hlabel _) he hz hmotion hv'
    have hdist : |(W.y₁ : ℝ) - z| ≤ 2 * R + 1 := hd.trans (by linarith only [hR])
    exact ⟨z, hcut, hzbound hWy hdist, J, _, W, v, hadm, hv, hvu, hdist⟩
  · let r := min vp u
    have hr : vMinus μ t L d n pr ω i b < (r : EReal) := by
      rw [hmv, EReal.coe_lt_coe_iff]
      exact lt_min hm hmu
    rw [strict_vMinus_eq_iInf μ t L d n pr ω i b hip] at hr
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp hr
    obtain ⟨w, hw⟩ := iInf_lt_iff.mp hy
    let e := strictLabelBit (LabelOne μ t L pr (primaryField ω) i b y)
    let J := strictLabelClass (LabelOne μ t L pr (primaryField ω) i b y)
    let κ : OptionKind := ⟨some (truncCut n (cutoff μ t L pr (primaryField ω) i b)), e, false⟩
    obtain ⟨W, hy, hw, v, hv, hvr⟩ := strict_exists_charged_optionWalk_of_lt hi (hH _).1 hw
    have hadm : κ.IsExtAdmissible n := strict_truncCut_admissible e hz
    have hvu := hvr.trans_le (min_le_right vp u)
    obtain ⟨hWy, hWw, hmotion⟩ := hshort J κ hadm W v hv (hvu.trans_le (le_add_of_nonneg_right hE))
    have he : strictLabelBit (LabelOne μ t L pr (primaryField ω) i b W.y₁) = e := by rw [hy]
    have hv' : optionValue μ t L d pr J (primaryField ω) (auxField ω) W +
        (strictCharge b J : EReal) < vPlus μ t L d pr ω i b := by
      rw [hv, hpv, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact hvr.trans_le (min_le_left vp u)
    have hcontinuation : continuation μ t L pr (primaryField ω) (i + 1) (W.y₂ + boolShift d e) ≤
        continuation μ t L pr (primaryField ω) (i + 1) W.y₂ + (E : EReal) := by
      cases e with
      | false =>
        simp only [boolShift, Bool.false_eq_true, ite_false, add_zero]
        exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr hE)
      | true => exact hshift W.y₂ hWw
    rcases strict_cutoff_near_minus_or_opposite J hi W hR (hWy.trans hn23)
        (hlabel _) he hz hmotion hcontinuation hv' with ⟨z, hcut, hd⟩ | ⟨hopp, hmotion', hbound⟩
    · have hdist : |(W.y₁ : ℝ) - z| ≤ 2 * R + 1 := hd.trans (by linarith only [hR])
      exact ⟨z, hcut, hzbound hWy hdist, J, κ, W, v, hadm, hv, hvu, hdist⟩
    · let w' := W.y₂ + boolShift d e
      have hw' : classMin μ t L pr (primaryField ω) (i + 1) b w' +
          continuation μ t L pr (primaryField ω) (i + 1) w' < ((u + E : ℝ) : EReal) := by
        refine hbound.trans_lt ?_
        rw [hv, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        exact add_lt_add_left hvu E
      obtain ⟨y', hlabel', hy'⟩ := strict_charged_crossing_lt_of_selected hip
        (hH w').1 (hH w').2 (hstrict w') hw'
      have hy'' : classMin μ t L pr (primaryField ω) i b y' +
          layerKernel μ t L i (primaryField ω) y' w' +
          continuation μ t L pr (primaryField ω) (i + 1) (w' - boolShift d false) <
            ((u + E : ℝ) : EReal) := by simpa only [boolShift, Bool.false_eq_true, ite_false,
            sub_zero] using hy'
      obtain ⟨W', hW'y, hW'w, v', hv', hv'u⟩ :=
        strict_exists_original_option_of_crossing hi hip (hH _).1 hy''
      obtain ⟨_, _, hW'motion⟩ := hshort _ _ (Or.inl ⟨rfl, rfl⟩) W' v' hv' hv'u
      have hoff := hW'motion (cutSite L (i + 1) W'.y₂) W'.mid.end_mem_support
      simp only [boolShift, Bool.false_eq_true, ite_false, sub_zero] at hoff
      rw [repair_lineOffset_crossing, hW'y, hW'w] at hoff
      have hdist : |(W.y₁ : ℝ) - y'| ≤ 2 * R := by
        have h₁ := abs_le.mp (show |(w' : ℝ) - W.y₁ - t * L| ≤ R from hmotion')
        have h₂ := abs_le.mp hoff
        exact abs_le.mpr ⟨by linarith only [h₁.2, h₂.1], by linarith only [h₁.1, h₂.2]⟩
      have hne : ¬(((W.y₁ : ℝ) : EReal) ≤ cutoff μ t L pr (primaryField ω) i b ↔
          ((y' : ℝ) : EReal) ≤ cutoff μ t L pr (primaryField ω) i b) := by
        intro heq
        exact hopp ((hlabel _).trans (heq.trans ((hlabel _).symm.trans hlabel')))
      obtain ⟨z, hcut, hd⟩ := strict_cutoff_dist_of_opposite hdist hne hz
      have hd' := hd.trans (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))
      exact ⟨z, hcut, hzbound hWy hd', J, κ, W, v, hadm, hv, hvu, hd'⟩

end FPPCurvature
