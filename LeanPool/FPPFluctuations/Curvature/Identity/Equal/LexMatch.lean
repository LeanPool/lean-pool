/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Ordinary
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.LexSplit
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Confinement
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.LexTransport
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.WalkTranslate
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Walks

/-! The two lexicographically selected walks have matching interiors.
The mark can be read from just the two cuts at the site. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem equal_unshift_value {x y : EReal} {a : ℝ} (h : y = x + (a : EReal)) :
    x = y + ((-a : ℝ) : EReal) := by
  rw [h, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

private theorem equal_siteY_of_selected (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L) (d : ℕ)
    (pr : LayerProblem) (ω : RSample) (o : Site) (hm : o.1 + 1 ≤ pr.m)
    (hgrp : ∀ J, (pr.grp J).Nonempty)
    (huniq : ∀ J : Cls, ∃! X : FullWalk L pr.m, IsLexOptimal μ t L pr J ω X)
    (A B : FullWalk L pr.m)
    (hA : IsLexOptimal μ t L pr .A ω A) (hB : IsLexOptimal μ t L pr .B ω B) :
    siteY μ t L d pr ω o =
      if walkCutHeight L o.1 A.walk ≠ walkCutHeight L o.1 B.walk ∧
        walkCutHeight L (o.1 + 1) A.walk = walkCutHeight L (o.1 + 1) B.walk ∧
        walkCutHeight L o.1 A.walk ∈ siteCell d o.2 then 1 else 0 := by
  classical
  rw [siteY]
  congr 1
  apply propext
  constructor
  · rintro ⟨A', B', hA', hB', hne, he, hcell⟩
    obtain ⟨U, _, hU⟩ := huniq .A
    obtain ⟨V, _, hV⟩ := huniq .B
    have ha : A' = A := (hU A' hA').trans (hU A hA).symm
    have hb : B' = B := (hV B' hB').trans (hV B hB).symm
    subst A'
    subst B'
    exact ⟨hne o.1 le_rfl, he, hcell⟩
  · rintro ⟨hne, he, hcell⟩
    refine ⟨A, B, hA, hB, fun c hc h => hne ?_, he, hcell⟩
    have ha := late_isLexOptimal_start μ t pr .A ω A hA
      (equal_levelMin_ne_top μ t L pr .A (primaryField ω) (hgrp .A)
        (equal_levelMin_ne_bot_of_lexOptimal hA))
    have hb := late_isLexOptimal_start μ t pr .B ω B hB
      (equal_levelMin_ne_top μ t L pr .B (primaryField ω) (hgrp .B)
        (equal_levelMin_ne_bot_of_lexOptimal hB))
    exact equal_lex_cutHeight_eq_of_meeting μ t hL pr ω A B hA hB ha hb (huniq .A) hc
      (Nat.le_of_succ_le hm) h

theorem equal_siteY_of_matched (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 1 ≤ L) (d : ℕ)
    (pr pr' : LayerProblem) (ω ω' : RSample) (o o' : Site) (bL : ℝ) (hbL : 0 ≤ bL)
    (hgrp : ∀ J, (pr.grp J).Nonempty) (hgrp' : ∀ J, (pr'.grp J).Nonempty)
    (c₁ c₂ c₁' c₂' : ℕ) (hc₁ : c₁ ≤ o.1) (hc₂ : o.1 + 1 ≤ c₂) (hc₂m : c₂ ≤ pr.m)
    (hc₁' : c₁' + o.1 = c₁ + o'.1) (hc₂' : c₂' + o.1 = c₂ + o'.1) (hc₂m' : c₂' ≤ pr'.m)
    (W₁ W₂ : Set ℤ) (E : Set (Edge 1))
    (hconf : ∀ (J : Cls) (W : OptionWalk L d pr.m o.1 ⟨none, false, false⟩),
      IsShortOption μ t L d pr bL J (primaryField ω) (auxField ω) W →
        W.cutHeight c₁ ∈ W₁ ∧ W.cutHeight c₂ ∈ W₂ ∧ W.InRegion c₁ c₂ E)
    (hconf' : ∀ (J : Cls) (W : OptionWalk L d pr'.m o'.1 ⟨none, false, false⟩),
      IsShortOption μ t L d pr' bL J (primaryField ω') (auxField ω') W →
        W.cutHeight c₁' ∈ (· + (o'.2 - o.2) * d) '' W₁ ∧
        W.cutHeight c₂' ∈ (· + (o'.2 - o.2) * d) '' W₂ ∧
        W.InRegion c₁' c₂' (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) '' E))
    (hprim : ∀ e ∈ E, primaryField ω'
      (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) e) = primaryField ω e)
    (hsec : ∀ e ∈ E, secondaryField ω'
      (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) e) = secondaryField ω e)
    (a : Cls → ℝ) (aH : ℝ)
    (harr : ∀ (J : Cls), ∀ y ∈ W₁, arrival μ t L pr' J (primaryField ω') c₁' (y + (o'.2 - o.2) * d)
      =
      arrival μ t L pr J (primaryField ω) c₁ y + (a J : EReal))
    (hcont : ∀ w ∈ W₂, continuation μ t L pr' (primaryField ω') c₂' (w + (o'.2 - o.2) * d) =
      continuation μ t L pr (primaryField ω) c₂ w + (aH : EReal))
    (s : Cls → ℝ) (sH : ℝ)
    (hsarr : ∀ (J : Cls), ∀ y ∈ W₁, secArrival μ t L pr' J ω' c₁' (y + (o'.2 - o.2) * d) =
      secArrival μ t L pr J ω c₁ y + (s J : EReal))
    (hscont : ∀ w ∈ W₂, secContinuation μ t L pr' ω' c₂' (w + (o'.2 - o.2) * d) =
      secContinuation μ t L pr ω c₂ w + (sH : EReal))
    (huniq : ∀ J : Cls, ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W)
    (huniq' : ∀ J : Cls, ∃! W : FullWalk L pr'.m, IsLexOptimal μ t L pr' J ω' W)
    (hσ : ∀ e, 1 ≤ secondaryField ω e) (hσ' : ∀ e, 1 ≤ secondaryField ω' e)
    (hM : ∀ J, levelMin μ t L pr' J (primaryField ω') =
      levelMin μ t L pr J (primaryField ω) + ((a J + aH : ℝ) : EReal)) :
    siteY μ t L d pr' ω' o' = siteY μ t L d pr ω o := by
  classical
  let k : ℤ := (o'.1 : ℤ) - o.1
  let δ : ℤ := (o'.2 - o.2) * d
  let v := vtx (k * L) δ
  have hc₁'o : c₁' ≤ o'.1 := by omega
  have hc₂'o : o'.1 + 1 ≤ c₂' := by omega
  have h₁ : (c₁' : ℤ) = c₁ + k := by dsimp only [k]; omega
  have h₂ : (c₂' : ℤ) = c₂ + k := by dsimp only [k]; omega
  have compare (J : Cls) (W : FullWalk L pr.m) (W' : FullWalk L pr'.m)
      (hW : IsLexOptimal μ t L pr J ω W) (hW' : IsLexOptimal μ t L pr' J ω' W') :
      ∀ j : ℤ, (c₁ : ℤ) ≤ j → j ≤ (c₂ : ℤ) →
        walkCutHeight L (j + k) W'.walk = walkCutHeight L j W.walk + δ := by
    obtain ⟨hy, hw, hd⟩ := equal_lex_confined μ t hL d pr J ω bL hbL o.1 c₁ c₂ hc₁ hc₂ hc₂m
      W₁ W₂ E (hconf J) W hW (hgrp J)
    obtain ⟨hy', hw', hd'⟩ := equal_lex_confined μ t hL d pr' J ω' bL hbL o'.1 c₁' c₂'
      hc₁'o hc₂'o hc₂m' ((· + δ) '' W₁) ((· + δ) '' W₂) (edgeShift v '' E) (hconf' J) W' hW' (hgrp'
        J)
    obtain ⟨V', hV', hVsec', hVcut'⟩ := equal_transport_lex_walk μ t hL pr pr' J ω ω' W hW
      (hgrp J) (hc₁.trans (Nat.le_of_succ_le hc₂)) hc₂m hc₂m' k δ h₁ h₂ (a J) aH (s J) sH
      (hM J) (harr J _ hy) (hcont _ hw) (hsarr J _ hy) (hscont _ hw) hσ'
      (fun e he h₁ h₂ => ⟨hprim _ (hd e he h₁ h₂), hsec _ (hd e he h₁ h₂)⟩)
    have h₁' : (c₁ : ℤ) = c₁' + (-k) := by omega
    have h₂' : (c₂ : ℤ) = c₂' + (-k) := by omega
    have hShift : vtx ((-k) * L) (-δ) = -v := by
      apply Prod.ext
      · exact neg_mul _ _
      · rfl
    obtain ⟨y, hy, hey⟩ := hy'
    obtain ⟨w, hw, hew⟩ := hw'
    change y + δ = walkCutHeight L c₁' W'.walk at hey
    change w + δ = walkCutHeight L c₂' W'.walk at hew
    have ⟨V, hV, hVsec, _⟩ := equal_transport_lex_walk μ t hL pr' pr J ω' ω W' hW'
      (hgrp' J) (hc₁'o.trans (Nat.le_of_succ_le hc₂'o)) hc₂m' hc₂m (-k) (-δ) h₁' h₂'
      (-(a J)) (-aH) (-(s J)) (-sH)
      (by rw [← neg_add]; exact equal_unshift_value (hM J))
      (by rw [← hey, add_neg_cancel_right]; exact equal_unshift_value (harr J y hy))
      (by rw [← hew, add_neg_cancel_right]; exact equal_unshift_value (hcont w hw))
      (by rw [← hey, add_neg_cancel_right]; exact equal_unshift_value (hsarr J y hy))
      (by rw [← hew, add_neg_cancel_right]; exact equal_unshift_value (hscont w hw)) hσ
      (by
        intro e he h₁ h₂
        obtain ⟨f, hf, heq⟩ := hd' e he h₁ h₂
        change edgeShift v f = _ at heq
        rw [hShift, ← heq, equal_edgeShift_inverse]
        exact ⟨(hprim f hf).symm, (hsec f hf).symm⟩)
    have hsecLe : (walkCost (secondaryField ω) W.walk : ℝ) ≤
        (walkCost (secondaryField ω) V.walk : ℝ) := NNReal.coe_le_coe.mpr (hW.2 V hV)
    have hV'le : walkCost (secondaryField ω') V'.walk ≤ walkCost (secondaryField ω') W'.walk := by
      apply NNReal.coe_le_coe.mp
      rw [hVsec']
      linarith only [hsecLe, hVsec]
    have hV'lex : IsLexOptimal μ t L pr' J ω' V' := ⟨hV', fun U hU => hV'le.trans (hW'.2 U hU)⟩
    obtain ⟨U, _, hU⟩ := huniq' J
    have hEq : W' = V' := (hU W' hW').trans (hU V' hV'lex).symm
    intro j hj hj₂
    exact hEq.symm ▸ hVcut' j hj hj₂
  obtain ⟨A, hA, _⟩ := huniq .A
  obtain ⟨B, hB, _⟩ := huniq .B
  obtain ⟨A', hA', _⟩ := huniq' .A
  obtain ⟨B', hB', _⟩ := huniq' .B
  have e₁ : (o'.1 : ℤ) = o.1 + k := by dsimp only [k]; omega
  have e₂ : (o'.1 : ℤ) + 1 = ((o.1 : ℤ) + 1) + k := by omega
  have hc₁₂ : (c₁ : ℤ) ≤ o.1 := by omega
  have hc₂₂ : (o.1 : ℤ) + 1 ≤ c₂ := by omega
  rw [equal_siteY_of_selected μ t hL d pr ω o (hc₂.trans hc₂m) hgrp huniq A B hA hB,
    equal_siteY_of_selected μ t hL d pr' ω' o' (hc₂'o.trans hc₂m') hgrp' huniq' A' B' hA' hB',
    e₂, e₁,
    compare .A A A' hA hA' _ hc₁₂ (by omega),
    compare .B B B' hB hB' _ hc₁₂ (by omega),
    compare .A A A' hA hA' _ (by omega) hc₂₂,
    compare .B B B' hB hB' _ (by omega) hc₂₂]
  simp only [δ, ne_eq, add_left_inj, equal_siteCell_add_iff]

end FPPCurvature
