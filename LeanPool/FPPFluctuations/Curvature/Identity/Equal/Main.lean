/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Ordinary
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.SmallWidth
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.LagTransfer
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.LexMatch

/-! Proposition i:equal (pl:3497–3519), conditional on the published two-sided option transfer. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

/-- Site statistics and ordinary minima agree in two matched instances (pl:3497–3519). -/
theorem siteVector_eq_of_matched_of_inputs
    (h_optionMin_transfer : ∀ (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (bL : ℝ) (_hbL : 0 < bL)
      (pr pr' : LayerProblem) (ω ω' : RSample) (o o' : Site) (c₁ c₂ c₁' c₂' : ℕ)
      (_hc₁ : c₁ < o.1) (_hc₂ : o.1 + 1 < c₂) (_hc₂m : c₂ ≤ pr.m)
      (_hc₁' : c₁' + o.1 = c₁ + o'.1) (_hc₂' : c₂' + o.1 = c₂ + o'.1) (_hc₂m' : c₂' ≤ pr'.m)
      (W₁ W₂ : Set ℤ) (E : Set (Edge 1))
      (_hconf : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
        ∀ W : OptionWalk L d pr.m o.1 κ,
          IsShortOption μ t L d pr bL J (primaryField ω) (auxField ω) W →
            W.cutHeight c₁ ∈ W₁ ∧ W.cutHeight c₂ ∈ W₂ ∧ W.InRegion c₁ c₂ E)
      (_hconf' : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o'.2) →
        ∀ W : OptionWalk L d pr'.m o'.1 κ,
          IsShortOption μ t L d pr' bL J (primaryField ω') (auxField ω') W →
            W.cutHeight c₁' ∈ (· + (o'.2 - o.2) * d) '' W₁ ∧
            W.cutHeight c₂' ∈ (· + (o'.2 - o.2) * d) '' W₂ ∧
            W.InRegion c₁' c₂' (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) '' E))
      (_hprim : ∀ e ∈ E, primaryField ω'
          (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) e) = primaryField ω e)
      (_hmod : ∀ e ∈ E, InLayer L o.1 e → ∀ z ∈ siteCell d o.2,
        modLayer L t d o'.1 (((z + (o'.2 - o.2) * d : ℤ) : ℝ) : EReal) (primaryField ω')
            (auxField ω') (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) e) =
          modLayer L t d o.1 ((z : ℝ) : EReal) (primaryField ω) (auxField ω) e)
      (a : Cls → ℝ) (aH : ℝ)
      (_harr : ∀ (J : Cls), ∀ y ∈ W₁, arrival μ t L pr' J (primaryField ω') c₁' (y + (o'.2 - o.2) *
        d) =
        arrival μ t L pr J (primaryField ω) c₁ y + (a J : EReal))
      (_hcont : ∀ w ∈ W₂, continuation μ t L pr' (primaryField ω') c₂' (w + (o'.2 - o.2) * d) =
        continuation μ t L pr (primaryField ω) c₂ w + (aH : EReal))
      (_hfin : ∀ J : Cls, levelMin μ t L pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t L pr J (primaryField ω) ≠ ⊤ ∧
        levelMin μ t L pr' J (primaryField ω') ≠ ⊥ ∧ levelMin μ t L pr' J (primaryField ω') ≠ ⊤),
      (∀ J : Cls, levelMin μ t L pr' J (primaryField ω') =
        levelMin μ t L pr J (primaryField ω) + ((a J + aH : ℝ) : EReal)) ∧
      ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) → ∀ y w : ℤ,
        (optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w <
            levelMin μ t L pr J (primaryField ω) + ((4 * bL : ℝ) : EReal) ∨
          optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift ((o'.2 - o.2) * d))
              (y + (o'.2 - o.2) * d) (w + (o'.2 - o.2) * d) <
            levelMin μ t L pr' J (primaryField ω') + ((4 * bL : ℝ) : EReal)) →
        optionMin μ t L d pr' J (primaryField ω') (auxField ω') o'.1 (κ.shift ((o'.2 - o.2) * d))
            (y + (o'.2 - o.2) * d) (w + (o'.2 - o.2) * d) =
          optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w + ((a J + aH : ℝ) : EReal))
    (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (bL : ℝ) (hbL : 0 < bL)
    (_hd : 1 ≤ d) (pr pr' : LayerProblem)
    (hgrp : ∀ J, (pr.grp J).Nonempty) (hgrp' : ∀ J, (pr'.grp J).Nonempty)
    (hsp : ∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y')
    (hsp' : ∀ y ∈ pr'.grp .A, ∀ y' ∈ pr'.grp .B, y < y')
    (ω ω' : RSample) (o o' : Site) (ho : 1 ≤ o.1) (ho' : 1 ≤ o'.1)
    (hcell : ∀ z ∈ siteCell d o.2, |(z : ℝ)| ≤ (n : ℝ) ^ 3)
    (hcell' : ∀ z ∈ siteCell d o'.2, |(z : ℝ)| ≤ (n : ℝ) ^ 3)
    (c₁ c₂ c₁' c₂' : ℕ)
    (hc₁ : c₁ < o.1) (hc₂ : o.1 + 1 < c₂) (hc₂m : c₂ ≤ pr.m)
    (hc₁' : c₁' + o.1 = c₁ + o'.1) (hc₂' : c₂' + o.1 = c₂ + o'.1) (hc₂m' : c₂' ≤ pr'.m)
    (W₁ W₂ : Set ℤ) (E : Set (Edge 1))
    (hconf : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
      ∀ W : OptionWalk L d pr.m o.1 κ,
        IsShortOption μ t L d pr bL J (primaryField ω) (auxField ω) W →
          W.cutHeight c₁ ∈ W₁ ∧ W.cutHeight c₂ ∈ W₂ ∧ W.InRegion c₁ c₂ E)
    (hconf' : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o'.2) →
      ∀ W : OptionWalk L d pr'.m o'.1 κ,
        IsShortOption μ t L d pr' bL J (primaryField ω') (auxField ω') W →
          W.cutHeight c₁' ∈ (· + (o'.2 - o.2) * d) '' W₁ ∧
          W.cutHeight c₂' ∈ (· + (o'.2 - o.2) * d) '' W₂ ∧
          W.InRegion c₁' c₂' (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) '' E))
    (hprim : ∀ e ∈ E, primaryField ω'
        (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) e) = primaryField ω e)
    (hsec : ∀ e ∈ E, secondaryField ω'
        (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) e) = secondaryField ω e)
    (hmod : ∀ e ∈ E, InLayer L o.1 e → ∀ z ∈ siteCell d o.2,
      modLayer L t d o'.1 (((z + (o'.2 - o.2) * d : ℤ) : ℝ) : EReal) (primaryField ω')
          (auxField ω') (edgeShift (vtx (((o'.1 : ℤ) - o.1) * L) ((o'.2 - o.2) * d)) e) =
        modLayer L t d o.1 ((z : ℝ) : EReal) (primaryField ω) (auxField ω) e)
    (a : Cls → ℝ) (aH : ℝ)
    (harr : ∀ (J : Cls), ∀ y ∈ W₁,
      arrival μ t L pr' J (primaryField ω') c₁' (y + (o'.2 - o.2) * d) =
        arrival μ t L pr J (primaryField ω) c₁ y + (a J : EReal))
    (hcont : ∀ w ∈ W₂, continuation μ t L pr' (primaryField ω') c₂' (w + (o'.2 - o.2) * d) =
      continuation μ t L pr (primaryField ω) c₂ w + (aH : EReal))
    (s : Cls → ℝ) (sH : ℝ)
    (hsarr : ∀ (J : Cls), ∀ y ∈ W₁,
      secArrival μ t L pr' J ω' c₁' (y + (o'.2 - o.2) * d) =
        secArrival μ t L pr J ω c₁ y + (s J : EReal))
    (hscont : ∀ w ∈ W₂, secContinuation μ t L pr' ω' c₂' (w + (o'.2 - o.2) * d) =
      secContinuation μ t L pr ω c₂ w + (sH : EReal))
    (huniq : ∀ J : Cls, ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W)
    (huniq' : ∀ J : Cls, ∃! W : FullWalk L pr'.m, IsLexOptimal μ t L pr' J ω' W)
    (hσ : ∀ e, 1 ≤ secondaryField ω e) (hσ' : ∀ e, 1 ≤ secondaryField ω' e) :
    (∀ J : Cls, levelMin μ t L pr' J (primaryField ω') =
      levelMin μ t L pr J (primaryField ω) + ((a J + aH : ℝ) : EReal)) ∧
    siteX μ t L d n pr' bL ω' o' = siteX μ t L d n pr bL ω o ∧
    siteXabs μ t L d n pr' bL ω' o' = siteXabs μ t L d n pr bL ω o ∧
    siteY μ t L d pr' ω' o' = siteY μ t L d pr ω o := by
  have hc₂'o : o'.1 + 1 < c₂' := by omega
  have hm : o.1 < pr.m := by omega
  have hm' : o'.1 < pr'.m := by omega
  have hbot (J : Cls) : levelMin μ t L pr J (primaryField ω) ≠ ⊥ := by
    obtain ⟨W, hW, _⟩ := huniq J
    exact equal_levelMin_ne_bot_of_lexOptimal hW
  have hbot' (J : Cls) : levelMin μ t L pr' J (primaryField ω') ≠ ⊥ := by
    obtain ⟨W, hW, _⟩ := huniq' J
    exact equal_levelMin_ne_bot_of_lexOptimal hW
  obtain ⟨hM, hOpt⟩ := h_optionMin_transfer μ t L d bL hbL pr pr' ω ω' o o' c₁ c₂ c₁' c₂'
    hc₁ hc₂ hc₂m hc₁' hc₂' hc₂m' W₁ W₂ E hconf hconf' hprim hmod a aH harr hcont
    (fun J => ⟨hbot J, equal_levelMin_ne_top μ t L pr J (primaryField ω) (hgrp J) (hbot J),
      hbot' J, equal_levelMin_ne_top μ t L pr' J (primaryField ω') (hgrp' J) (hbot' J)⟩)
  refine ⟨hM, ?_⟩
  by_cases hL : 2 ≤ L
  · have ⟨hX, hXabs⟩ := equal_siteX_and_abs μ t hL d n pr pr' ω ω' o o' bL hbL ho ho' hm hm'
      hgrp hgrp' hsp hsp' hcell hcell' hbot hbot' (fun J => a J + aH) hM hOpt
    refine ⟨hX, hXabs, ?_⟩
    exact equal_siteY_of_matched μ t (by omega) d pr pr' ω ω' o o' bL hbL.le hgrp hgrp'
      c₁ c₂ c₁' c₂' hc₁.le hc₂.le hc₂m hc₁' hc₂' hc₂m' W₁ W₂ E
      (fun J => hconf J _ (Or.inl ⟨rfl, rfl⟩))
      (fun J => hconf' J _ (Or.inl ⟨rfl, rfl⟩))
      hprim hsec a aH harr hcont s sH hsarr hscont huniq huniq' hσ hσ' hM
  · have ⟨hX, hXabs⟩ := equal_siteX_zero_of_small_width μ t L d n (by omega) pr bL ω o ho (by omega)
    have ⟨hX', hXabs'⟩ := equal_siteX_zero_of_small_width μ t L d n (by omega) pr' bL ω' o' ho' (by
      omega)
    have hY := equal_siteY_zero_of_small_width μ t L d (by omega) pr ω o ho
    have hY' := equal_siteY_zero_of_small_width μ t L d (by omega) pr' ω' o' ho'
    exact ⟨hX'.trans hX.symm, hXabs'.trans hXabs.symm, hY'.trans hY.symm⟩

end FPPCurvature
