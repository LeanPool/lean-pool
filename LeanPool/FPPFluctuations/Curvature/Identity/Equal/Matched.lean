/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Main
import LeanPool.FPPFluctuations.Curvature.Identity.Transfer.Main

/-! Proposition i:equal for two matched instances (pl:3497–3519). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

/-- **Prop i:equal** (pl:3497–3519). -/
theorem siteVector_eq_of_matched (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (bL : ℝ) (hbL : 0 < bL)
    (hd : 1 ≤ d) (pr pr' : LayerProblem)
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
  exact siteVector_eq_of_matched_of_inputs optionMin_transfer μ t L d n bL hbL hd pr pr'
    hgrp hgrp' hsp hsp' ω ω' o o' ho ho' hcell hcell' c₁ c₂ c₁' c₂'
    hc₁ hc₂ hc₂m hc₁' hc₂' hc₂m' W₁ W₂ E hconf hconf' hprim hsec hmod a aH harr hcont
    s sH hsarr hscont huniq huniq' hσ hσ'

end FPPCurvature
