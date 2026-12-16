/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Window
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Input
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! The short-option part of the window estimate gives confinement at the two cuts. -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Apply the short-option window bounds, allowing the additional error within the modified layer.
-/
theorem typA_window_from_marks (μ : PtNorm 1) (t h b D : ℝ) (L d r : ℕ)
    (pr : LayerProblem) (β : ℝ) (o : Site) (ω : RSample) (a err : ℝ)
    (hL : 1 ≤ L) (hr : 0 < (r : ℝ)) (hh : h ≤ 1) (hbD : b < D / 2)
    (ho : o.1 ≤ pr.m) (hleft : (r : ℝ) ≤ (o.1 : ℝ) * L) (hright : (r : ℝ) ≤ ((pr.m - o.1 : ℕ) : ℝ)
      * L)
    (hspos : 1 ≤ ⌊h * r / L⌋₊) (herr : 0 ≤ err) (hsmall : a + err ≤ b)
    (hbound : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
      ∀ W : OptionWalk L d pr.m o.1 κ, IsShortOption μ t L d pr β J (primaryField ω) (auxField ω) W
        →
      (∀ v ∈ W.pre.support ++ W.post.support,
        |scaledU (siteVertex L d o) r v| ≤ h → |scaledY μ t (siteVertex L d o) r v| ≤ a) ∧
      ∀ v ∈ W.mid.support,
        |scaledU (siteVertex L d o) r v| ≤ h → |scaledY μ t (siteVertex L d o) r v| ≤ a + err) :
    ShortConfined μ t L d pr β o (o.1 - ⌊h * r / L⌋₊) (o.1 + ⌊h * r / L⌋₊)
      (windowHeights t L d o r h b (scaleW μ r t) (-1))
      (windowHeights t L d o r h b (scaleW μ r t) 1)
      {e | |relHeight t (siteVertex L d o) (edgeMidpoint e)| < D / 2 * scaleW μ r t} ω := by
  obtain ⟨hl, hu⟩ := typA_window_cuts (show 0 < L by omega) ho hh hleft hright
  apply typA_shortConfined_of_vertex μ t r h b D L d pr β o ω hL hr hbD hl hspos hu
  intro J κ hκ W hW v hv hvU
  obtain ⟨houter, hmid⟩ := hbound J κ hκ W hW
  have ha : a ≤ b := by linarith only [herr, hsmall]
  rcases List.mem_append.mp hv with hv | hv
  · rcases List.mem_append.mp hv with hv | hv
    · exact (houter v (List.mem_append_left _ hv) hvU).trans ha
    · exact (hmid v hv hvU).trans hsmall
  · exact (houter v (List.mem_append_right _ hv) hvU).trans ha

end FPPCurvature
